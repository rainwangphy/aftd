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

import fcntl
import json
import os
import re
import subprocess
import threading
import time
import uuid
from collections import deque
from contextlib import contextmanager
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, Sequence

from ..config import Config, TRUSTED_AXIOMS
from .repl import ReplError, ReplPool, ReplResponse, ReplTimeout
from .source import (
    _binder_region,
    banned_constructs,
    bound_names,
    module_of,
    module_suffix,
    private_declared_names,
    rename_declaration,
)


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
    # The info trees, only when `elaborate(..., infotree=...)`.
    infotree: list = field(default_factory=list)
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

# Tactic modules of our own (lean/AFTD/Tactic/). The REPL imports them at
# startup, so an agent can use their tactics anywhere; a node's module imports
# one only when its source uses one of the tactic's names, so that the modules
# already on disk -- and the compiled knowledge base the REPL imports -- stay
# exactly as they were. They are deliberately not in `AFTD.Prelude`: changing
# the prelude rebuilds every module of the knowledge base.
TACTIC_MODULES: dict[str, re.Pattern] = {
    "AFTD.Tactic.NumBounds": re.compile(r"\bnum_(?:bounds|ineq)\b"),
}


def _max_map_count() -> int | None:
    """The kernel's limit on one process's memory maps (Linux), else None."""
    try:
        with open("/proc/sys/vm/max_map_count") as f:
            return int(f.read().strip())
    except (OSError, ValueError):
        return None


def tactic_imports(source: str) -> list[str]:
    """The tactic modules a node's source needs, by the tactic names it uses."""
    return [m for m, used in TACTIC_MODULES.items() if used.search(source)]


class LeanEnv:
    """Owns the Lean project, the REPL pool, and the committed-declaration log."""

    # Set by a caller working through entries: no check starts past it.
    deadline: float | None = None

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
        self._repair_preload_imports = False
        self._preload_import_repairs: dict[Path, tuple[str, str]] = {}
        self._tactics_lock = threading.Lock()
        self._tactics_built = False
        prelude = [*cfg.prelude_imports, *self.tactic_modules()]
        self.bundles = None
        # True, or (a list of lanes) set to True by the daemon in those lanes
        if getattr(cfg, "repl_bundles", False) is True:
            from .bundles import Bundles
            self.bundles = Bundles(cfg, self.root, prelude, log=self.log)
        self._bundles_failed = False
        self.pool = ReplPool(
            self.root,
            size=cfg.workers,
            log=self.log,
            max_growth_gb=cfg.repl_max_growth_gb,
            max_age_h=cfg.repl_max_age_h,
            prelude_imports=prelude,
            startup_timeout=cfg.repl_startup_timeout,
            max_heartbeats=cfg.max_heartbeats,
            max_rec_depth=cfg.max_rec_depth,
            lean_options=cfg.lean_options,
            preload=self._preload if compiled_log else None,
            preload_failed=self._preload_failed,
            lean_path=[self.bundles.dir] if self.bundles else (),
        )

    def _preload(self) -> tuple[list[tuple[str, str]], list[str]]:
        """What a fresh REPL imports instead of replaying: the preload bundles
        when they hold anything (aftd/lean/bundles.py), else the nodes' own
        compiled modules."""
        if self.bundles and not self._bundles_failed:
            try:
                entries, mods = self.bundles.preload(self._committed_log())
            except Exception as e:  # never worse than the modules
                self.log(f"repl: the preload bundles could not be read ({type(e).__name__}: {e})")
                entries, mods = [], []
            if entries:
                self.log(f"repl: importing preload bundles for {len(entries)} declarations ({mods[0]})")
                self._bundles_tried = True
                return entries, mods
        self._bundles_tried = False
        return self.compiled_kb(compact_imports=True)

    def _preload_failed(self) -> bool:
        """Importing the preload failed: if it was the bundles, this process
        uses the modules from now on (True: try that); else replay."""
        if self.bundles and getattr(self, "_bundles_tried", False) and not self._bundles_failed:
            self._bundles_failed = True
            self.log("repl: importing the preload bundles failed; using the compiled modules from now on")
            return True
        return False

    def build_bundles(self, store, max_bundles: int | None = None) -> str:
        """Bring the preload bundles up to the knowledge base (the scheduler's
        hourly job). The prelude's .oleans must be current: they are hashed."""
        if not self.bundles:
            return "repl_bundles is off"
        self.build_tactics()
        return self.bundles.build(store.proved_in_order(), store.first_proved_at(),
                                  max_bundles=max_bundles)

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
        self.build_tactics()

    def tactic_modules(self) -> list[str]:
        """The tactic modules this Lean project has (see `TACTIC_MODULES`)."""
        return [m for m in TACTIC_MODULES if self.module_source(m).exists()]

    def module_source(self, module: str) -> Path:
        return self.root / (module.replace(".", "/") + ".lean")

    def build_tactics(self) -> None:
        """Build the tactic modules whose `.olean` is missing or older than the
        source: the REPL imports them at startup and cannot build them. Once
        per process; `lake build` of a node builds them anyway through its
        imports."""
        if self._tactics_built:
            return
        with self._tactics_lock:
            if self._tactics_built:
                return
            stale = [
                m for m in self.tactic_modules()
                if not self.olean_path(m).exists()
                or self.olean_path(m).stat().st_mtime < self.module_source(m).stat().st_mtime
            ]
            if stale:
                self.log(f"lean: building {', '.join(stale)}")
                ok, out = self.lake_build(stale, timeout=self.cfg.lake_build_timeout)
                if not ok:
                    raise LeanError(f"`lake build {' '.join(stale)}` failed:\n{out[-3000:]}")
            self._tactics_built = True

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
        private_names: Iterable[str] = (),
    ) -> CheckResult:
        diags = self._diags(resp)
        axioms = self._axioms(diags)
        for name in set(check_axioms) & set(private_names):
            if name in axioms:
                continue
            suffix = "." + name
            matches = [full for full in axioms if full.endswith(suffix)
                       and re.fullmatch(r"_private(?:\..+)?\.\d+", full[:-len(suffix)])]
            if len(matches) == 1:
                # Lean checked the requested private declaration, but printed
                # its internal name. Keep every reported axiom, including the
                # internal entry, and leave public name checks exact.
                axioms[name] = axioms[matches[0]]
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
            infotree=resp.infotree,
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
        infotree: str | None = None,
    ) -> CheckResult:
        """Elaborate a snippet against the current knowledge-base environment."""
        if self.deadline and time.time() >= self.deadline:
            return CheckResult(
                ok=False,
                diagnostics=[Diagnostic("error", 0, 0, "not checked: this entry is over its "
                                        "time limit (add_entry_minutes)")],
            )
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
            # Full names: under `open Classical`, Lean prints `Classical.choice`
            # as `choice`, which the trusted set would not recognise.
            cmd += "\n" + "\n".join(
                f"set_option pp.fullNames true in\n#print axioms {n}"
                for n in check_axioms
            )
        t0 = time.time()
        try:
            session = self.pool.acquire()
        except ReplTimeout:
            return CheckResult(ok=False, timed_out=True, elapsed=time.time() - t0)
        except ReplError as e:
            return CheckResult(
                ok=False,
                elapsed=time.time() - t0,
                diagnostics=[Diagnostic("error", 0, 0, f"Lean REPL error: {e}")],
            )
        try:
            session.sync(self._committed_log(), timeout=self.cfg.commit_timeout)
            resp = session.run(
                cmd,
                timeout=timeout or self.cfg.check_timeout,
                all_tactics=all_tactics,
                infotree=infotree,
            )
        except ReplTimeout:
            try:
                session.restart()
            except Exception:
                # A failed restart must not replace the original timeout with
                # a traceback or leave a half-started session in the pool.
                session.stop()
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
        return self._finish(resp, check_axioms, time.time() - t0, allow_sorry,
                            private_names=private_declared_names(source))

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

    def elaborated_type(self, statement: str) -> str:
        """The statement's type as Lean elaborates it, fully explicit (`pp.all`).

        The text-level fingerprint cannot see that `a ∣ b` and `Dvd.dvd a b`
        are the same claim; the elaborated type can. '' when Lean cannot say
        (the statement does not elaborate, or its header could not be renamed).
        """
        probe = f"_aftd_fp_{uuid.uuid4().hex[:10]}"
        decl = rename_declaration(statement.strip().rstrip(":=").rstrip(), probe)
        if probe not in decl:
            return ""
        res = self.elaborate(
            f"{decl} := by sorry\n\nset_option pp.all true in\n#check @{probe}",
            allow_sorry=True,
        )
        if not res.ok:
            return ""
        rx = re.compile(rf"^@?{re.escape(probe)}\s*:\s*(.*)\Z", re.S)
        for d in res.diagnostics:
            m = rx.match(d.text.strip())
            if m:
                return " ".join(m.group(1).split())
        return ""

    def same_elaborated_type(self, first: str, second: str) -> bool | None:
        """Check an elaborated fingerprint collision without pretty-print truncation.

        Fingerprints are only a lookup aid: `pp.maxSteps` can replace the end
        of two different large types by the same ellipsis. Ask Lean whether
        their actual types are definitionally equal before treating a match as
        a duplicate. Match up to four universe parameters under every renaming;
        an inconclusive check must leave the memory gate closed.
        """
        names = [f"_aftd_cmp_{uuid.uuid4().hex[:10]}" for _ in range(2)]
        decls = []
        for statement, name in zip((first, second), names):
            decl = rename_declaration(statement.strip().rstrip(":=").rstrip(), name)
            head = _binder_region(decl)
            if name not in head or len(head) == len(decl):
                return None
            body = decl[len(head) + 1:]
            head, changed = re.subn(r"\b(?:theorem|lemma)\b", "noncomputable def", head, count=1)
            if not changed:
                return None
            decls.append(f"{head} : Prop := {body}")
        cmd = f"""{decls[0]}
{decls[1]}
run_meta do
  let a ← Lean.getConstInfo `{names[0]}
  let b ← Lean.getConstInfo `{names[1]}
  if a.levelParams.length != b.levelParams.length || a.levelParams.length > 4 then
    Lean.logInfo "AFTD_TYPE_COMPARE_UNKNOWN"
  else
    let some av := a.value? | Lean.logInfo "AFTD_TYPE_COMPARE_UNKNOWN"; return
    let some bv := b.value? | Lean.logInfo "AFTD_TYPE_COMPARE_UNKNOWN"; return
    let rec quantify : Lean.Expr → Lean.Expr
      | .lam name type body info => .forallE name type (quantify body) info
      | expr => expr
    let levels := (List.range a.levelParams.length).map fun i =>
      Lean.Level.param (Lean.Name.mkSimple s!"{names[0]}_u{{i}}")
    let left := (quantify av).instantiateLevelParams a.levelParams levels
    let mut equal := false
    for order in levels.permutations do
      let right := (quantify bv).instantiateLevelParams b.levelParams order
      if ← Lean.Meta.isDefEq left right then
        equal := true
        break
    Lean.logInfo (if equal then "AFTD_TYPE_COMPARE_EQUAL" else "AFTD_TYPE_COMPARE_DIFFERENT")
"""
        res = self.elaborate(cmd)
        if not res.ok:
            return None
        messages = {d.text.strip() for d in res.diagnostics}
        if "AFTD_TYPE_COMPARE_EQUAL" in messages:
            return True
        if "AFTD_TYPE_COMPARE_DIFFERENT" in messages:
            return False
        return None

    # Tried in order; each either closes the goal or fails, so `first` never
    # stops on a tactic that merely made progress.
    TRIVIAL_COMBINATOR = (
        "by first | (simp_all; done) | omega | decide | linarith | positivity | (aesop; done)"
    )
    _NOT_A_LEMMA = frozenset({"fun", "show", "by", "let", "have", "match", "if", "λ"})

    def closes_by(self, statement: str, tactic: str, heartbeats: int = 20000) -> bool:
        """Whether `by <tactic>` proves the statement within the heartbeat
        limit, `#print axioms` vouching for it (kb/knowledge_base.py `_reuse_probe`)."""
        name = f"_aftd_reuse_{uuid.uuid4().hex[:10]}"
        decl = rename_declaration(statement.strip().rstrip(":=").rstrip(), name)
        if name not in decl:
            return False
        res = self.elaborate(f"set_option maxHeartbeats {int(heartbeats)} in\n{decl} := by {tactic}",
                             check_axioms=[name])
        return bool(res.verified and name in res.axioms)

    def trivial_probe(self, statement: str, heartbeats: int = 40000) -> tuple[str, str, str] | None:
        """(verdict, detail, proof) when automation closes the statement outright.

        `verdict` is `duplicate_of` when `exact?` finds an existing lemma that
        is the statement (`detail` is its name), `trivial` when a fixed tactic
        combinator or `exact?` closes it some other way. None when neither
        does within the heartbeat limit -- the usual case for anything worth
        proving. A proof is only believed when `#print axioms` vouches for it.
        """
        name = f"_aftd_triv_{uuid.uuid4().hex[:10]}"
        decl = rename_declaration(statement.strip().rstrip(":=").rstrip(), name)
        if name not in decl:
            return None
        head = f"set_option maxHeartbeats {int(heartbeats)} in\n{decl}"

        res = self.elaborate(f"{head} := {self.TRIVIAL_COMBINATOR}", check_axioms=[name])
        if res.verified and name in res.axioms:
            return "trivial", "closed by a fixed automation combinator", f":= {self.TRIVIAL_COMBINATOR}"

        res = self.elaborate(f"{head} := by exact?", check_axioms=[name])
        if not (res.verified and name in res.axioms):
            return None
        suggestion = ""
        for d in res.diagnostics:
            m = re.search(r"Try this:\s*(.+)", d.text, re.S)
            if m:
                # Recent Lean tags the suggestion: `Try this: [apply] exact foo`.
                suggestion = re.sub(r"^\[\w+\]\s*", "", " ".join(m.group(1).split()))
                break
        if not suggestion:
            return None
        term = re.sub(r"^(exact|refine|apply)\s+", "", suggestion).lstrip("@")
        lemma = re.match(r"[^\W\d][\w.'₀-₉]*", term)
        bound = set(bound_names(decl))
        if lemma and lemma.group(0) not in self._NOT_A_LEMMA and lemma.group(0) not in bound:
            return "duplicate_of", lemma.group(0), f":= by {suggestion}"
        return "trivial", f"`exact?` closes it: {suggestion}", f":= by {suggestion}"

    # Tier 1 cannot cheat: it succeeds only when the goal is the assumption up
    # to definitional unfolding. Tier 2 searches, so it can close a goal on its
    # own, and is only believed when a control without the assumption fails.
    IMPLY_DEFEQ = "  first\n    | exact h\n    | (intros; exact h)\n    | apply h\n"
    IMPLY_SEARCH = (
        "  first\n"
        "    | (intros; solve_by_elim [h])\n"
        "    | tauto\n"
        "    | (simp_all; done)\n"
        "    | (aesop; done)\n"
    )

    def implies(self, assume: str, goal: str, heartbeats: int = 40000) -> str:
        """Does `goal` follow from `assume` by automation? `yes`, `trivial`, `unknown`.

        Each side is a declaration (`theorem t ... : ...`) or the name of an
        existing constant. The assumption is taken with `sorry` -- it is the
        hypothesis, not a hole: the derivation itself must go through. `trivial`
        means the goal is closed without the assumption, so nothing follows
        about the two. `unknown` is the usual answer for anything deep.
        """
        tag = uuid.uuid4().hex[:8]

        def side(stmt: str, name: str) -> tuple[str, str]:
            stmt = stmt.strip().rstrip(":=").rstrip()
            if re.fullmatch(r"[^\W\d][\w.'₀-₉]*", stmt):
                return "", stmt  # an existing constant
            decl = rename_declaration(stmt, name)
            return (decl, name) if name in decl else ("", "")

        a_decl, a_ref = side(assume, f"_aftd_imp_a{tag}")
        g_decl, g_ref = side(goal, f"_aftd_imp_g{tag}")
        if not a_ref or not g_ref:
            return "unknown"
        head = f"{a_decl} := sorry\n\n" if a_decl else ""
        hb = f"set_option maxHeartbeats {int(heartbeats)} in\n"

        def goal_decl(name: str) -> str:
            if g_decl:
                return rename_declaration(g_decl, name)
            return f"theorem {name} : type_of% @{g_ref}"

        def run(src: str) -> bool:
            try:
                return self.elaborate(src, allow_sorry=True).ok
            except Exception as e:
                self.log(f"implies: probe failed: {type(e).__name__}: {e}")
                return False

        def derive(tactics: str, suffix: str) -> bool:
            return run(f"{head}{hb}{goal_decl(f'_aftd_imp_d{suffix}{tag}')} := by\n"
                       f"  have h := @{a_ref}\n{tactics}")

        if derive(self.IMPLY_DEFEQ, "e"):
            return "yes"
        if run(f"{hb}{goal_decl(f'_aftd_imp_c{tag}')} := by\n  have h := trivial\n{self.IMPLY_SEARCH}"):
            return "trivial"
        return "yes" if derive(self.IMPLY_SEARCH, "s") else "unknown"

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
            *tactic_imports(node.source()),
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

    def _preload_roots(self, modules: list[str]) -> list[str]:
        """Direct imports whose transitive imports cover the verified modules.

        Called under the build lock after the sources have built. If a header
        cannot be read, or the import graph is cyclic, keep the full list.
        """
        selected = set(modules)
        deps: dict[str, set[str]] = {}
        try:
            for module in modules:
                imports: set[str] = set()
                with self.module_source(module).open() as source:
                    for line in source:
                        line = line.strip()
                        if not line:
                            continue
                        if not line.startswith("import "):
                            break
                        imports.update(line.split("--", 1)[0].split()[1:])
                deps[module] = imports & selected
        except OSError:
            return modules

        incoming = dict.fromkeys(modules, 0)
        for imports in deps.values():
            for dependency in imports:
                incoming[dependency] += 1
        roots = [module for module in modules if incoming[module] == 0]
        queue = deque(roots)
        visited = 0
        while queue:
            module = queue.popleft()
            visited += 1
            for dependency in deps[module]:
                incoming[dependency] -= 1
                if incoming[dependency] == 0:
                    queue.append(dependency)
        return roots if visited == len(modules) else modules

    def compiled_kb(self, *, compact_imports: bool = False) -> tuple[list[tuple[str, str]], list[str]]:
        """What a fresh REPL session can import instead of replaying: the
        longest prefix of the replay log whose modules match the knowledge base
        and build. `lake build` brings their `.olean`s up to date first (it
        rebuilds what changed, by content, not by date), so what is imported
        is what Lean compiled from those very sources. Nothing, if it fails:
        the session then replays everything, as it always could."""
        # Hold the same cross-process lock through header reconciliation,
        # compilation and any rollback. Another preload must not observe an
        # unverified replacement while waiting for its own build.
        with self._build_guard():
            ok = False
            self._repair_preload_imports = True
            try:
                entries = self._compiled_log() if self._compiled_log else []
                self._repair_preload_imports = False
                if not entries:
                    return [], []
                mods = [m for _, _, m in entries]
                t0 = time.time()
                ok, out = self._lake_build_locked(mods, timeout=self.cfg.lake_build_timeout)
                if not ok and self._preload_import_repairs:
                    # A staged repair may be what failed: without them the
                    # prefix only ends where it did, instead of nothing being
                    # compiled at all -- every start would stage and fail again.
                    self.log(f"repl: the build with {len(self._preload_import_repairs)} "
                             f"repaired module(s) failed; rolling them back\n{out[-1500:]}")
                    self._roll_back_preload_repairs()
                    entries = self._compiled_log() if self._compiled_log else []
                    if not entries:
                        return [], []
                    mods = [m for _, _, m in entries]
                    ok, out = self._lake_build_locked(mods, timeout=self.cfg.lake_build_timeout)
                if not ok:
                    self.log(f"repl: the compiled knowledge base did not build; replaying it instead\n{out[-1500:]}")
                    return [], []
                self.log(f"repl: {len(mods)} compiled modules up to date in {time.time() - t0:.0f}s")
                cap = self._compiled_module_cap()
                if cap is not None and len(entries) > cap:
                    self.log(f"repl: importing the first {cap} of {len(entries)} compiled modules, "
                             f"replaying the rest: more would pass vm.max_map_count "
                             f"({_max_map_count()}); raise it to import them all")
                    entries = entries[:cap]
                    mods = mods[:cap]
                imports = self._preload_roots(mods) if compact_imports else mods
                if len(imports) != len(mods):
                    self.log(f"repl: importing {len(imports)} roots for {len(mods)} compiled modules")
                return [(i, src) for i, src, _ in entries], imports
            finally:
                self._repair_preload_imports = False
                if not ok:
                    self._roll_back_preload_repairs()
                self._preload_import_repairs.clear()

    def _compiled_module_cap(self) -> int | None:
        """How many knowledge-base modules one REPL may import before its
        memory maps pass vm.max_map_count; None where that is not known."""
        limit = _max_map_count()
        if limit is None:
            return None
        return max(0, limit - self.cfg.repl_base_maps - self.cfg.repl_map_margin)

    def _roll_back_preload_repairs(self) -> None:
        for path, (original, replacement) in self._preload_import_repairs.items():
            try:
                if path.read_text() == replacement:
                    self._write_preload_file(path, original)
            except OSError as e:
                self.log(f"repl: could not restore {path}: {e}")
        self._preload_import_repairs.clear()

    @staticmethod
    def _write_preload_file(path: Path, text: str) -> None:
        tmp = path.with_name(f".{path.name}.{uuid.uuid4().hex}.tmp")
        try:
            tmp.write_text(text)
            os.replace(tmp, path)
        finally:
            tmp.unlink(missing_ok=True)

    def repair_preload_imports(self, path: Path, expected: str, original: str) -> bool:
        """Stage a generated header; the caller has checked the entire body.

        This is allowed only inside `compiled_kb`'s locked build transaction.
        A plain cache lookup stays read-only. The existing comment and proof
        are retained, and no replacement is imported without a successful build.
        """
        if not self._repair_preload_imports or path.read_text() != original:
            return False

        def split_header(text: str) -> tuple[str, str]:
            lines = text.splitlines(keepends=True)
            k = 0
            while k < len(lines) and (lines[k].startswith("import ") or not lines[k].strip()):
                k += 1
            return "".join(lines[:k]), "".join(lines[k:])

        old_header, body = split_header(original)
        header, _ = split_header(expected)
        if (not old_header.strip() or not header.strip()
                or any(line.startswith("import ") for line in body.splitlines())):
            return False
        # Keep the existing subset of declared imports. A newly proved helper
        # may occur later in the replay log and was unnecessary for this proof;
        # adding it here could import a module beyond the checked prefix.
        allowed = {line for line in header.splitlines() if line.startswith("import ")}
        replacement = "".join(
            line for line in old_header.splitlines(keepends=True)
            if not line.startswith("import ") or line.rstrip("\r\n") in allowed
        ) + body
        self._preload_import_repairs[path] = (original, replacement)
        self._write_preload_file(path, replacement)
        self.log(f"repl: reconciling stale imports in {path.name} before its offline build")
        return True

    def repair_preload_body(self, path: Path, expected: str, original: str,
                            prefix_modules: set[str]) -> bool:
        """Stage the store's proof in place of a module whose body differs.

        Two accepts of one node can race -- the reuse sweep or an `aftd add`
        batch against a lane's prover -- and leave the module with one proof and
        the store with the other. The prefix of the compiled knowledge base
        ended there, and every fresh REPL replayed everything after it (1,215
        declarations, 20-30 min, on 2026-11-06). The store is the record: its
        proof passed Lean when accepted, and the build that follows checks it
        again, or the repair is rolled back. Only inside `compiled_kb`'s locked
        build transaction, and only when every knowledge-base module it imports
        is already in the prefix: importing one past it would declare what the
        replay declares again.
        """
        if not self._repair_preload_imports or path.read_text() != original:
            return False
        kb = [line.split()[1] for line in expected.splitlines()
              if line.startswith("import AFTD.Kb.") and len(line.split()) == 2]
        if any(m not in prefix_modules for m in kb):
            return False
        self._preload_import_repairs[path] = (original, expected)
        self._write_preload_file(path, expected)
        self.log(f"repl: {path.name} held another proof than the store's; "
                 f"rewrote it from the store before its offline build")
        return True

    def regenerate_root(self, names: Sequence[str]) -> Path:
        by_domain: dict[str, list[str]] = {}
        for n in names:
            by_domain.setdefault(self._domain_of(n) or "", []).append(
                self.node_module(n)
            )
        # The tactic modules too, so that `lake build` builds them and a REPL
        # that imports the whole root (`import AFTD`) has their tactics.
        lines = ["import AFTD.Prelude", *(f"import {m}" for m in self.tactic_modules())]
        for domain in sorted(by_domain, key=lambda d: (d == "", d)):
            lines += ["", f"-- {domain or 'unclassified'}"]
            lines += [f"import {m}" for m in sorted(set(by_domain[domain]))]
        p = self.root / "AFTD.lean"
        # Atomically: the daemon's lanes and Claude Code's `aftd add` rewrite
        # it from their own processes, and a `lake build` may be reading it.
        # Separate PID namespaces can give concurrent writers the same PID.
        self._write_preload_file(p, "\n".join(lines) + "\n")
        return p

    @contextmanager
    def _build_guard(self):
        # And across processes: the daemon's Prover and Claude Code's
        # `aftd add` build in the same tree.
        lock = self.root / ".lake" / "aftd-build.lock"
        lock.parent.mkdir(parents=True, exist_ok=True)
        with self._build_lock, open(lock, "a") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX)
            yield

    def _lake_build_locked(
        self, targets: Sequence[str] = (), timeout: int | None = None
    ) -> tuple[bool, str]:
        """Run only while holding `_build_guard`."""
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

    def lake_build(
        self, targets: Sequence[str] = (), timeout: int | None = None
    ) -> tuple[bool, str]:
        """Full offline re-verification via `lake build` (slow; used by `verify`)."""
        with self._build_guard():
            return self._lake_build_locked(targets, timeout)

    def lake_build_batched(self, target: str, timeout: int | None = None) -> tuple[bool, str]:
        """`lake build target`, together with the other modules waiting for
        the build lock. A build's time is mostly each `lean` loading Mathlib
        (minutes on this machine), and lake runs them side by side: on 24
        October one module took 243 s, three together 205 s. So a request
        joins a queue, and whoever gets the lock builds the whole queue at
        once and leaves each waiting request its result. Should the batch
        fail, each module is built again alone -- the ones built pass at once
        -- so a module's verdict and report are its own."""
        qdir = self.root / ".lake" / "aftd-build-queue"
        qdir.mkdir(parents=True, exist_ok=True)
        me = qdir / f"{os.getpid()}-{threading.get_ident()}-{uuid.uuid4().hex[:8]}"
        tmp = me.with_suffix(".tmp")
        tmp.write_text(json.dumps({"target": target, "timeout": timeout}))
        os.replace(tmp, me.with_suffix(".want"))
        lock = self.root / ".lake" / "aftd-build.lock"
        with self._build_lock, open(lock, "a") as fh:
            fcntl.flock(fh, fcntl.LOCK_EX)
            done = me.with_suffix(".done")
            if done.exists():  # built in the batch of the one before
                r = json.loads(done.read_text())
                done.unlink(missing_ok=True)
                return r["ok"], r["out"]
            batch: dict[Path, dict] = {}
            for w in sorted(qdir.glob("*.want")):
                try:
                    d = json.loads(w.read_text())
                    pid = int(w.name.split("-", 1)[0])
                    os.kill(pid, 0)  # its process waits still
                except (OSError, ValueError):
                    w.unlink(missing_ok=True)
                    continue
                batch[w] = d
            batch.setdefault(me.with_suffix(".want"), {"target": target, "timeout": timeout})
            targets = list(dict.fromkeys(d["target"] for d in batch.values()))
            tmo = max(d["timeout"] or self.cfg.lake_build_timeout for d in batch.values())
            ok, out = self._lake(targets, tmo)
            results = {t: (ok, out) for t in targets}
            if not ok and len(targets) > 1:
                results = {t: self._lake([t], tmo) for t in targets}
            for w, d in batch.items():
                if w != me.with_suffix(".want"):
                    r = results[d["target"]]
                    t2 = w.with_suffix(".tmp")
                    t2.write_text(json.dumps({"ok": r[0], "out": r[1]}))
                    os.replace(t2, w.with_suffix(".done"))
                w.unlink(missing_ok=True)
            for old in qdir.glob("*.done"):  # left by a process that died waiting
                if time.time() - old.stat().st_mtime > 86400:
                    old.unlink(missing_ok=True)
            return results[target]

    def _lake(self, targets: Sequence[str], timeout: int) -> tuple[bool, str]:
        """One `lake build`, the build lock held by the caller."""
        try:
            p = subprocess.run(["lake", "build", *targets], cwd=self.root,
                               capture_output=True, text=True, timeout=timeout)
        except subprocess.TimeoutExpired:
            return False, "lake build timed out"
        return p.returncode == 0, (p.stdout + "\n" + p.stderr)[-8000:]
