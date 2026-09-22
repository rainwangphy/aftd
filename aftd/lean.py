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

import re
import shutil
import subprocess
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Callable, Iterable, Sequence

from .config import Config, TRUSTED_AXIOMS
from .repl import ReplError, ReplPool, ReplResponse, ReplSession, ReplTimeout

_IDENT_SPLIT = re.compile(r"[^A-Za-z0-9']+")

# Declaration kinds that introduce a *concept* rather than assert something about
# one. They are treated differently everywhere: they are `proved` as soon as they
# elaborate (there is nothing to prove), their bodies are what a back-translation
# has to unfold, and they are the one thing the Proposer may not originate.
DEFINITION_KINDS = frozenset(
    {"def", "abbrev", "instance", "structure", "class", "inductive"}
)

_DECL_RE = re.compile(
    r"^[ \t]*(?:@\[[^\]]*\][ \t]*\n?[ \t]*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|axiom|opaque|example)"
    r"\s+([A-Za-z_][A-Za-z0-9_.'!?]*)",
    re.MULTILINE,
)

# Constructs that would let an agent smuggle in an unchecked assumption or a
# non-terminating definition. `axiom` and `native_decide` are also caught by the
# axiom check; these are rejected earlier with a clearer message.
BANNED = [
    (re.compile(r"^\s*axiom\s", re.M), "`axiom` declarations are not allowed"),
    (
        re.compile(r"\bnative_decide\b"),
        "`native_decide` is not allowed (it adds Lean.ofReduceBool)",
    ),
    (
        re.compile(r"^\s*(unsafe|partial)\s+def\b", re.M),
        "`unsafe`/`partial` definitions are not allowed",
    ),
    (re.compile(r"@\[\s*implemented_by"), "`@[implemented_by]` is not allowed"),
    (
        re.compile(r"\bimport\b"),
        "drop the `import` line -- Mathlib and every proved knowledge-base node are already in scope",
    ),
]


def module_suffix(name: str) -> str:
    """`myhill_nerode_iff` -> `MyhillNerodeIff` (a legal, case-stable module name)."""
    parts = [p for p in _IDENT_SPLIT.split(name) if p]
    return "".join(p[:1].upper() + p[1:] for p in parts) or "Anon"


def module_of(name: str, domain: str = "") -> str:
    """`AFTD.Kb.Tcs.MyhillNerodeIff`, or `AFTD.Kb.MyhillNerodeIff` with no domain.

    The knowledge base is browsed by people, and 68 modules in one directory,
    ordered by nothing but the alphabet, put `Equilibria` between
    `DataStructures` and `Graphs`. The curriculum has two levels; so does this.
    """
    seg = f"{module_suffix(domain)}." if domain else ""
    return f"AFTD.Kb.{seg}{module_suffix(name)}"


def declared_names(source: str) -> list[str]:
    return [m.group(2) for m in _DECL_RE.finditer(source) if m.group(1) != "example"]


_NAME_TOKEN = re.compile(r"[A-Za-z][A-Za-z0-9]*")
_QUANTIFIED = re.compile(r"[∀∃]\s*([^,:()\[\]{}⦃⦄]+)")
_BINDER_GROUP = re.compile(r"[({\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:")
_OPENERS, _CLOSERS = "([{⦃", ")]}⦄"


def _binder_region(statement: str) -> str:
    """The part of a signature before the conclusion's colon.

    Found by depth, because types are full of colons and only the one at
    paren-depth zero separates the binders from what is being claimed.
    """
    depth = 0
    for i, ch in enumerate(statement):
        if ch in _OPENERS:
            depth += 1
        elif ch in _CLOSERS:
            depth -= 1
        elif ch == ":" and depth == 0:
            return statement[:i] if statement[i : i + 2] != ":=" else statement
    return statement


def binder_names(statement: str) -> set[str]:
    """Every variable the declaration binds, lowercased.

    Both the declaration's own binders and anything a `∀`/`∃` introduces in the
    conclusion -- a name can overreach either way.
    """
    names: set[str] = set()
    for m in _BINDER_GROUP.finditer(_binder_region(statement)):
        names.update(w.lower() for w in m.group(1).split() if w[:1].isalpha())
    for m in _QUANTIFIED.finditer(statement):
        names.update(w.lower() for w in m.group(1).split() if w[:1].isalpha())
    return names


def name_overreach(name: str, statement: str) -> list[str]:
    """Words in the declaration's name that are really just bound variables.

    `p_subset_np_inter_conp` over `(P NP : Language α → Prop)` reads, to anyone
    scanning an index, as a theorem about P and NP. It is not: it holds of any
    two predicates, and `NP` is a variable the statement quantifies away. The
    Lean is right and the informal text can be honest about it while the *name*
    still promises a specificity the statement does not have -- which the
    round-trip cannot see, since it compares the Lean with the English and both
    agree.

    One-letter words are ignored: `p` in a name is too generic to be a claim.
    """
    bound = binder_names(statement)
    return [t for t in _NAME_TOKEN.findall(name) if len(t) >= 2 and t.lower() in bound]


def rename_declaration(source: str, new_name: str) -> str:
    """Rewrite the name of the first declaration in `source`.

    Used to elaborate two versions of the same statement side by side without a
    name collision. Textual, but it edits exactly the span `_DECL_RE` matched as
    the name, so binders and the conclusion are untouched.
    """
    m = _DECL_RE.search(source)
    if not m:
        return source
    return source[: m.start(2)] + new_name + source[m.end(2) :]


def banned_constructs(source: str) -> list[str]:
    return [msg for rx, msg in BANNED if rx.search(source)]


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


_AX_RE = re.compile(r"'([^']+)' depends on axioms: \[([^\]]*)\]")
_NOAX_RE = re.compile(r"'([^']+)' does not depend on any axioms")


class LeanEnv:
    """Owns the Lean project, the REPL pool, and the committed-declaration log."""

    def __init__(
        self,
        cfg: Config,
        committed_log: Callable[[], list[tuple[str, str]]] | None = None,
        log: Callable[[str], None] | None = None,
        domain_of: Callable[[str], str] | None = None,
    ):
        self.cfg = cfg
        self.root = Path(cfg.lean_dir)
        self.kb_dir = self.root / "AFTD" / "Kb"
        self.log = log or (lambda m: None)
        self._committed_log = committed_log or (lambda: [])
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

    def name_is_free(self, name: str) -> bool:
        """True when `name` is not already a Mathlib or knowledge-base declaration."""
        r = self.elaborate(f"#check @{name}")
        return not r.ok

    # --------------------------------------------------------- materialising
    def node_module(self, name: str) -> str:
        """The module a node lives in, domain segment included."""
        return module_of(name, self._domain_of(name))

    def node_path(self, name: str) -> Path:
        domain = self._domain_of(name)
        d = self.kb_dir / module_suffix(domain) if domain else self.kb_dir
        return d / f"{module_suffix(name)}.lean"

    def write_node_file(self, node, dep_names: Sequence[str]) -> Path:
        """Persist a node as its own Lean module (for `lake build` reproducibility)."""
        self.ensure_ready()
        mods = [
            "AFTD.Prelude",
            *[self.node_module(d) for d in dep_names],
            *node.imports,
        ]
        header = "\n".join(f"import {m}" for m in dict.fromkeys(mods))
        text = (
            f"{header}\n\n"
            f"/-!\n# {node.name}\n\nTopic: {node.topic}   Node: {node.id}\n\n"
            f"{node.informal}\n-/\n\n"
            f"{node.source().strip()}\n"
        )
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
        for d in self.kb_dir.glob("*/"):
            (d / stem).unlink(missing_ok=True)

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
