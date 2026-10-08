"""The Lean 4 / Mathlib verifier -- the only component allowed to say "proved".

Nothing an LLM writes is believed. A node counts as proved only when

  1. Lean elaborates it with zero errors, and
  2. `#print axioms` for every declaration it introduces lists nothing outside
     {propext, Classical.choice, Quot.sound}.

Condition (2) subsumes the usual "grep for sorry" check and also rules out
`native_decide` (`Lean.ofReduceBool`) and any `axiom` an agent declares itself.

Elaboration goes through a persistent REPL (see `repl.py`); the on-disk Lean
modules under `lean/AFTD/Kb/` are written so the whole knowledge base can be
rebuilt from scratch with `lake build`, which is the reproducibility story.
"""

from __future__ import annotations

import json
import re
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, Sequence

from ..config import Config, TRUSTED_AXIOMS
from .repl import ReplError, ReplPool, ReplResponse, ReplTimeout
from .source import banned_constructs, module_of, module_suffix


@dataclass
class Diagnostic:
    severity: str
    line: int
    column: int
    text: str

    def format(self) -> str:
        return f"[{self.severity}] line {self.line}, col {self.column}: {self.text}"


@dataclass
class CheckResult:
    ok: bool  # elaborated with no errors
    verified: bool = False  # ok AND every axiom is trusted
    diagnostics: list[Diagnostic] = field(default_factory=list)
    axioms: dict[str, list[str]] = field(default_factory=dict)
    untrusted: dict[str, list[str]] = field(default_factory=dict)
    sorries: list[dict] = field(default_factory=list)
    # Per-tactic goal states, only when `elaborate(..., all_tactics=True)`.
    tactics: list[dict] = field(default_factory=list)
    timed_out: bool = False
    elapsed: float = 0.0
    info: str = ""

    @property
    def errors(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.severity == "error"]

    @property
    def warnings(self) -> list[Diagnostic]:
        return [d for d in self.diagnostics if d.severity == "warning"]

    def report(self, max_chars: int = 8000, include_info: bool = False) -> str:
        """Compact, model-readable feedback -- this is the prover's error channel."""
        if self.timed_out:
            return (
                "TIMEOUT: Lean did not finish elaborating. The proof is too "
                "expensive -- avoid `decide` on large types, huge `simp` sets, "
                "and deeply recursive `omega`/`ring_nf` calls."
            )
        lines: list[str] = []
        if self.errors:
            lines.append(f"{len(self.errors)} error(s):")
            lines += [d.format() for d in self.errors[:25]]
        if self.untrusted:
            lines.append("UNTRUSTED AXIOMS -- this does NOT count as a proof:")
            for k, v in self.untrusted.items():
                extra = " (this is `sorry`)" if "sorryAx" in v else ""
                lines.append(f"  {k} depends on {v}{extra}")
        warn = [d for d in self.warnings if "unused variable" not in d.text]
        if warn:
            lines.append(f"{len(warn)} warning(s):")
            lines += [d.format() for d in warn[:15]]
        if include_info:
            # `#check`, `#print`, `exact?` and friends answer through info messages.
            info = [d for d in self.diagnostics if d.severity == "information"]
            if info:
                lines.append(f"{len(info)} info message(s):")
                lines += [d.format() for d in info[:25]]
        if self.info:
            lines.append(self.info)
        if not lines:
            lines.append("OK: elaborated cleanly; all axioms trusted.")
        out = "\n".join(lines)
        return out if len(out) <= max_chars else out[:max_chars] + "\n... (truncated)"


class LeanError(RuntimeError):
    pass


# A name may itself contain `'` (`hamming_ball'_disjoint`), never a space.
_AX_RE = re.compile(r"'(\S+)' depends on axioms: \[([^\]]*)\]")
_USES_RE = re.compile(r"AFTD-USES (\S+) ::(.*)")

# What a declaration uses, by Lean: the constants in its type and value, and
# in those of what it generated (`proof_1`, `match_1`, a structure's
# constructor), which carry its name as a prefix. Instances and lemmas a
# tactic found are in the term; a bound variable called `F` is not.
_USES_PROBE = """
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for r in [@NAMES@] do
    let mut todo : Array Name := #[r]
    let mut seen : NameSet := {}
    let mut out : NameSet := {}
    while !todo.isEmpty do
      let c := todo.back!
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some ci := env.find? c | continue
      let us : Array Name := match ci with
        | .inductInfo i => i.ctors.foldl (init := i.type.getUsedConstants) fun acc k =>
            match env.find? k with
            | some kc => acc ++ kc.type.getUsedConstants
            | none => acc
        | ci => ci.type.getUsedConstants ++
            ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for u in us do
        if u != r && r.isPrefixOf u then todo := todo.push u
        else if u != r then out := out.insert u
    logInfo m!"AFTD-USES {r.toString false} :: {" ".intercalate (out.toList.map (·.toString false))}"
"""
_NOAX_RE = re.compile(r"'(\S+)' does not depend on any axioms")


class LeanEnv:
    """Owns the Lean project, the REPL pool, and the committed-declaration log."""

    def __init__(
        self,
        cfg: Config,
        committed_log: Callable[[], list[tuple[str, str]]] | None = None,
        log: Callable[[str], None] | None = None,
        domain_of: Callable[[str], str] | None = None,
        compiled_log: Callable[[], list[tuple[str, str, str]]] | None = None,
    ):
        self.cfg = cfg
        self.root = Path(cfg.lean_dir)
        self.kb_dir = self.root / "AFTD" / "Kb"
        self.log = log or (lambda m: None)
        self._committed_log = committed_log or (lambda: [])
        # (node id, source, module) for the proved nodes whose module on disk
        # is what the knowledge base would write: a fresh REPL session imports
        # those compiled, and replays only what comes after.
        self._compiled_log = compiled_log
        # Which domain a node belongs to, by name. Only the store knows, and
        # `LeanEnv` is built in places that have no store, so it is a callback
        # and its absence means the flat layout.
        self._domain_of = domain_of or (lambda name: "")
        self._build_lock = threading.Lock()
        self.pool = ReplPool(
            self.root,
            size=cfg.workers,
            log=self.log,
            prelude_imports=cfg.prelude_imports,
            startup_timeout=cfg.repl_startup_timeout,
            max_heartbeats=cfg.max_heartbeats,
            max_rec_depth=cfg.max_rec_depth,
            lean_options=cfg.lean_options,
            preload=self.compiled_kb if compiled_log else None,
        )

    # ------------------------------------------------------------ bookkeeping
    def ensure_ready(self) -> None:
        if (
            not (self.root / "lakefile.toml").exists()
            and not (self.root / "lakefile.lean").exists()
        ):
            raise LeanError(
                f"No Lean project at {self.root}. Run scripts/setup_lean.sh first."
            )
        if not (self.root / "AFTD" / "Prelude.lean").exists():
            raise LeanError(
                "lean/AFTD/Prelude.lean is missing. Run scripts/setup_lean.sh."
            )
        if not (self.root / ".lake/repl/.lake/build/bin/repl").exists():
            raise LeanError("The Lean REPL is not built. Run scripts/setup_lean.sh.")
        self.kb_dir.mkdir(parents=True, exist_ok=True)

    @property
    def mathlib_src(self) -> Path:
        return self.root / ".lake" / "packages" / "mathlib" / "Mathlib"

    def shutdown(self) -> None:
        self.pool.shutdown()

    # ------------------------------------------------------------- internals
    @staticmethod
    def _diags(resp: ReplResponse) -> list[Diagnostic]:
        out = []
        for m in resp.messages:
            pos = m.get("pos") or {}
            # The REPL says "info"; everything here was written against Lean's
            # own spelling, "information", and silently matched nothing --
            # `#check` and `exact?` answers never reached the prover.
            sev = m.get("severity", "information")
            out.append(
                Diagnostic(
                    "information" if sev == "info" else sev,
                    pos.get("line", 0),
                    pos.get("column", 0),
                    (m.get("data") or "").strip(),
                )
            )
        if resp.error:
            out.append(Diagnostic("error", 0, 0, resp.error))
        return out

    @staticmethod
    def _axioms(diags: Iterable[Diagnostic]) -> dict[str, list[str]]:
        found: dict[str, list[str]] = {}
        for d in diags:
            for m in _AX_RE.finditer(d.text):
                found[m.group(1)] = [
                    a.strip() for a in m.group(2).split(",") if a.strip()
                ]
            for m in _NOAX_RE.finditer(d.text):
                found[m.group(1)] = []
        return found

    def _finish(
        self,
        resp: ReplResponse,
        check_axioms: Sequence[str],
        elapsed: float,
        allow_sorry: bool,
    ) -> CheckResult:
        diags = self._diags(resp)
        axioms = self._axioms(diags)
        # `#print axioms` output is informational noise once parsed.
        diags = [
            d
            for d in diags
            if not (
                d.severity == "information"
                and (
                    "depends on axioms" in d.text
                    or "does not depend on any axioms" in d.text
                )
            )
        ]
        errors = [d for d in diags if d.severity == "error"]
        ok = not errors
        untrusted = {
            k: [a for a in v if a not in TRUSTED_AXIOMS]
            for k, v in axioms.items()
            if any(a not in TRUSTED_AXIOMS for a in v)
        }
        if allow_sorry:
            untrusted = {
                k: [a for a in v if a != "sorryAx"] for k, v in untrusted.items()
            }
            untrusted = {k: v for k, v in untrusted.items() if v}
        missing = [n for n in check_axioms if n not in axioms]
        info = ""
        if missing and ok:
            ok = False
            diags.append(
                Diagnostic(
                    "error",
                    0,
                    0,
                    f"expected declaration(s) {missing} but they were not defined. "
                    f"The declaration name must match the statement exactly.",
                )
            )
        return CheckResult(
            ok=ok,
            verified=ok and not untrusted,
            diagnostics=diags,
            axioms=axioms,
            untrusted=untrusted,
            sorries=resp.sorries,
            tactics=resp.tactics,
            elapsed=elapsed,
            info=info,
        )

    # ------------------------------------------------------------ public API
    def elaborate(
        self,
        source: str,
        *,
        check_axioms: Sequence[str] = (),
        allow_sorry: bool = False,
        timeout: int | None = None,
        extra_imports: Sequence[str] = (),
        all_tactics: bool = False,
    ) -> CheckResult:
        """Elaborate a snippet against the current knowledge-base environment."""
        self.ensure_ready()
        bad = banned_constructs(source)
        if bad:
            return CheckResult(
                ok=False, diagnostics=[Diagnostic("error", 0, 0, b) for b in bad]
            )
        cmd = source.strip()
        if extra_imports:
            # Extra Mathlib modules cannot be imported mid-session; the prelude
            # already carries all of Mathlib, so this is only a hint.
            cmd = f"open {' '.join(extra_imports)} in\n{cmd}" if False else cmd
        if check_axioms:
            cmd += "\n" + "\n".join(f"#print axioms {n}" for n in check_axioms)
        t0 = time.time()
        session = self.pool.acquire()
        try:
            session.sync(self._committed_log(), timeout=self.cfg.commit_timeout)
            resp = session.run(
                cmd,
                timeout=timeout or self.cfg.check_timeout,
                all_tactics=all_tactics,
            )
        except ReplTimeout:
            session.restart()
            return CheckResult(ok=False, timed_out=True, elapsed=time.time() - t0)
        except ReplError as e:
            try:
                session.restart()
            except Exception:
                pass
            return CheckResult(
                ok=False,
                elapsed=time.time() - t0,
                diagnostics=[Diagnostic("error", 0, 0, f"Lean REPL error: {e}")],
            )
        finally:
            self.pool.release(session)
        return self._finish(resp, check_axioms, time.time() - t0, allow_sorry)

    def used_constants(
        self, source: str, names: Sequence[str], timeout: int | None = None
    ) -> dict[str, set[str]] | None:
        """The constants each of `names` uses once `source` is elaborated, as
        Lean reports them; None when Lean could not say (an error, a timeout,
        a name it did not report), so the caller falls back to the text."""
        if not names:
            return {}
        quoted = ", ".join(json.dumps(n, ensure_ascii=False) + ".toName" for n in names)
        r = self.elaborate(source.rstrip() + "\n" + _USES_PROBE.replace("@NAMES@", quoted),
                           timeout=timeout)
        if not r.ok:
            return None
        found: dict[str, set[str]] = {}
        for d in r.diagnostics:
            m = _USES_RE.match(d.text)
            if m:
                found[m.group(1)] = set(m.group(2).split())
        return found if all(n in found for n in names) else None

    def name_is_free(self, name: str) -> bool:
        """True when `name` is not already a Mathlib or knowledge-base declaration.

        `#print` resolves only constants. `#check @A.b` also accepts field
        notation on a constant `A`: with `def DecisionTree : ℕ → Type`, it
        elaborates `DecisionTree.eval` as `Function.eval DecisionTree`, and a
        free name was reported as taken by Mathlib."""
        r = self.elaborate(f"#print {name}")
        return not r.ok

    # --------------------------------------------------------- materialising
    def node_module(self, name: str) -> str:
        """The module a node lives in, domain segment included."""
        return module_of(name, self._domain_of(name))

    def node_path(self, name: str) -> Path:
        domain = self._domain_of(name)
        d = self.kb_dir / module_suffix(domain) if domain else self.kb_dir
        return d / f"{module_suffix(name)}.lean"

    def node_text(self, node, dep_names: Sequence[str]) -> str:
        """The Lean module a node is written as."""
        mods = [
            "AFTD.Prelude",
            *[self.node_module(d) for d in dep_names],
            *node.imports,
        ]
        header = "\n".join(f"import {m}" for m in dict.fromkeys(mods))
        from ..kb.provenance import header_line  # aftd.kb imports aftd.lean

        prov = header_line(node.meta or {})
        return (
            f"{header}\n\n"
            f"/-!\n# {node.name}\n\nTopic: {node.topic}   Node: {node.id}\n\n"
            + (f"{prov}\n\n" if prov else "")
            + f"{node.informal}\n-/\n\n"
            f"{node.source().strip()}\n"
        )

    def write_node_file(self, node, dep_names: Sequence[str]) -> Path:
        """Persist a node as its own Lean module (for `lake build` reproducibility)."""
        self.ensure_ready()
        text = self.node_text(node, dep_names)
        p = self.node_path(node.name)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text)
        return p

    def remove_node_file(self, name: str) -> None:
        # A rename removes the file under the *old* name, which the store can no
        # longer resolve to a domain, so every domain directory is swept rather
        # than trusting the lookup to answer for a name that is already gone.
        stem = f"{module_suffix(name)}.lean"
        (self.kb_dir / stem).unlink(missing_ok=True)
        # Not `glob("*/")`: before Python 3.11 that also yields files (.DS_Store).
        for d in self.kb_dir.iterdir():
            if d.is_dir():
                (d / stem).unlink(missing_ok=True)

    def olean_path(self, module: str) -> Path:
        return self.root / ".lake" / "build" / "lib" / "lean" / (module.replace(".", "/") + ".olean")

    def clear_build(self, module: str) -> None:
        """Remove what `lake build` wrote for `module` (olean, ilean, trace, ...)."""
        o = self.olean_path(module)
        if o.parent.is_dir():
            for f in o.parent.glob(f"{o.stem}.*"):
                f.unlink(missing_ok=True)

    def built(self, module: str) -> bool:
        """Whether `module` has an `.olean`; Lean writes none for a module with an error."""
        return self.olean_path(module).exists()

    def compiled_kb(self) -> tuple[list[tuple[str, str]], list[str]]:
        """What a fresh REPL session can import instead of replaying: the
        longest prefix of the replay log whose modules match the knowledge base
        and build. `lake build` brings their `.olean`s up to date first (it
        rebuilds what changed, by content, not by date), so what is imported
        is what Lean compiled from those very sources. Nothing, if it fails:
        the session then replays everything, as it always could."""
        entries = self._compiled_log() if self._compiled_log else []
        if not entries:
            return [], []
        mods = [m for _, _, m in entries]
        t0 = time.time()
        ok, out = self.lake_build(mods, timeout=self.cfg.lake_build_timeout)
        if not ok:
            self.log(f"repl: the compiled knowledge base did not build; replaying it instead\n{out[-1500:]}")
            return [], []
        self.log(f"repl: {len(mods)} compiled modules up to date in {time.time() - t0:.0f}s")
        return [(i, src) for i, src, _ in entries], mods

    def regenerate_root(self, names: Sequence[str]) -> Path:
        by_domain: dict[str, list[str]] = {}
        for n in names:
            by_domain.setdefault(self._domain_of(n) or "", []).append(
                self.node_module(n)
            )
        lines = ["import AFTD.Prelude"]
        for domain in sorted(by_domain, key=lambda d: (d == "", d)):
            lines += ["", f"-- {domain or 'unclassified'}"]
            lines += [f"import {m}" for m in sorted(set(by_domain[domain]))]
        p = self.root / "AFTD.lean"
        p.write_text("\n".join(lines) + "\n")
        return p

    def lake_build(
        self, targets: Sequence[str] = (), timeout: int | None = None
    ) -> tuple[bool, str]:
        """Full offline re-verification via `lake build` (slow; used by `verify`)."""
        with self._build_lock:
            try:
                p = subprocess.run(
                    ["lake", "build", *targets],
                    cwd=self.root,
                    capture_output=True,
                    text=True,
                    timeout=timeout or self.cfg.lake_build_timeout,
                )
            except subprocess.TimeoutExpired:
                return False, "lake build timed out"
        return p.returncode == 0, (p.stdout + "\n" + p.stderr)[-8000:]
