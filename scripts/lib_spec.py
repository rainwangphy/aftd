"""Write an `aftd import` spec for results of a Lean library, with everything
they need.

TCSlib (https://github.com/Shilun-Allan-Li/tcslib) ships `dep_graph.json`, a
declaration-level dependency graph read off its build; for the other libraries
(EconCSLib, CSLib) `scripts/lean_dep_graph.py` writes one from their own
compiled checkout. Given the results to bring in, this takes their dependency
closure in the library, in dependency order, and writes one spec item per
declaration:

* the declaration made self-contained: the file context it was elaborated in
  (`open`, `variable`, `include`, `omit`, `universe`, `set_option`, local
  attributes and notation, in force at that point) goes in front as `cmd in`
  lines, so Lean applies the same rules to it as in the original file; the
  namespace goes into the name; `private` goes, since every node is its own
  module; `noncomputable section` becomes `noncomputable` on the definition;
* `depends_on`: its direct dependencies in the closure;
* where it comes from: repository, commit, file, original name;
* topic, provenance (`literature` for the results asked for and every
  definition, `lemma` for the rest) and the informal statement: TCSlib's own
  dataset where it has one, else the docstring.

The clone is read as data; nothing in it is run. `aftd import` then compares
each item with the original, and the compiler has the last word.

    python3 scripts/lib_spec.py CLONE NAMES.txt -o spec.json [--lib tcslib]
    python3 scripts/lib_spec.py CLONE --all -o spec.json --lib econcslib
"""

from __future__ import annotations

import argparse
import gzip
import json
import re
import subprocess
import sys
from dataclasses import dataclass, field
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb.lean_import import _DECL, _chunks, blocks, project_options  # noqa: E402
from aftd.kb.store import join_body  # noqa: E402
from aftd.lean.source import _strip_comments  # noqa: E402

PRIV = re.compile(r"_private\.[\w.]+?\.0\.")


@dataclass
class Lib:
    """A library to import from: where it is published, its root module,
    module prefix -> our topic (the longest matching prefix wins), and the
    modules `--all` leaves out."""
    name: str
    repo: str
    root: str
    topics: dict[str, str]
    exclude: tuple[str, ...] = ()


TCSLIB_TOPICS = {
    "TCSlib.ErrorCorrectingCodes": "information",
    "TCSlib.ErrorCorrectingCodes.QuantumHamming": "quantum",
    "TCSlib.ErrorCorrectingCodes.QuantumSingleton": "quantum",
    "TCSlib.ErrorCorrectingCodes.QuantumCodes": "quantum",
    "TCSlib.BooleanAnalysis": "combinatorics",
    "TCSlib.BooleanAnalysis.ArrowTheorem": "social_choice",
    "TCSlib.BooleanAnalysis.BLR": "interactive",
    "TCSlib.BooleanAnalysis.LMN": "circuits",
    "TCSlib.BooleanAnalysis.Switching": "circuits",
    "TCSlib.BooleanAnalysis.SwitchingLemma": "circuits",
    "TCSlib.CommunicationComplexity": "communication",
    "TCSlib.CommunicationComplexity.NewmanTheorem.Pinsker": "information",
    "TCSlib.CommunicationComplexity.NewmanTheorem.KLDivergence": "information",
    "TCSlib.CommunicationComplexity.NewmanTheorem.TVDistance": "information",
    "TCSlib.CommunicationComplexity.NewmanTheorem.Entropy": "information",
    "TCSlib.GraphTheory": "graphs",
    "TCSlib.LearningTheory": "learning",
    "TCSlib.LearningTheory.Minimax": "equilibria",
    "TCSlib.LearningTheory.JohnsonLindenstrauss": "concentration",
    "TCSlib.Cryptography": "cryptography",
    "TCSlib.Complexity": "complexity_basics",
    "TCSlib.Complexity.NPReductions": "np_completeness",
}

LIBS = {
    "tcslib": Lib("TCSlib", "https://github.com/Shilun-Allan-Li/tcslib", "TCSlib", TCSLIB_TOPICS),
    "econcslib": Lib("EconCSLib", "https://github.com/gametheoryinlean/EconCSLib", "EconCSLib", {
        "EconCSLib": "equilibria",
        "EconCSLib.Algorithm.Online": "online_algorithms",
        "EconCSLib.Foundation.CostM": "algorithms",
        "EconCSLib.Foundation.Preference": "social_choice",
        "EconCSLib.Foundation.Profile": "social_choice",
        "EconCSLib.Foundation.Utility": "general_equilibrium",
        "EconCSLib.GameTheory.CoalitionalGame": "general_equilibrium",
        "EconCSLib.MarketDesign.Matching": "matching_markets",
        "EconCSLib.MechanismDesign": "mechanism_design",
        "EconCSLib.SocialChoice": "social_choice",
        "EconCSLib.SocialChoice.FairDivision": "fair_division",
        "EconCSLib.Math.FixedPoint": "general_equilibrium",
        "EconCSLib.Math.LinearAlgebra": "lp_duality",
        "EconCSLib.Math.LinearProgramming": "lp_duality",
        "EconCSLib.Math.Simplex": "lp_duality",
    }, exclude=("EconCSLib.Examples", "EconCSLib.OpenProblem")),
    "cslib": Lib("CSLib", "https://github.com/leanprover/cslib", "Cslib", {
        "Cslib": "computability",
        "Cslib.Algorithms": "algorithms",
        "Cslib.Computability.Automata": "automata",
        "Cslib.Computability.Languages": "automata",
        "Cslib.Computability.Distributed": "distributed",
        "Cslib.Crypto": "cryptography",
        "Cslib.Foundations.Combinatorics": "combinatorics",
        "Cslib.Foundations.Data": "algorithms",
        "Cslib.Foundations.Logic": "proof_theory",
        "Cslib.Languages.CCS": "distributed",
        "Cslib.Languages.Mech": "distributed",
        "Cslib.Languages.StatefulProcesses": "distributed",
        "Cslib.Logics": "proof_theory",
        "Cslib.Logics.HML": "distributed",
        "Cslib.MachineLearning": "learning",
        "Cslib.Probability": "randomness",
    }),
    # One repository, two roots that do not import each other; PhyslibAlpha
    # (its lighter-review area) and Physlib.Meta (linters, the informal-result
    # commands) stay out.
    "physlib": Lib("Physlib", "https://github.com/leanprover-community/physlib", "Physlib", {
        "Physlib": "classical_mechanics",
        "Physlib.ClassicalMechanics": "classical_mechanics",
        "Physlib.SpaceAndTime": "classical_mechanics",
        "Physlib.Units": "classical_mechanics",
        "Physlib.Mathematics": "classical_mechanics",
        "Physlib.Relativity": "special_relativity",
        "Physlib.SpaceAndTime.SpaceTime": "special_relativity",
        "Physlib.QuantumMechanics": "quantum_mechanics",
        "Physlib.ProbabilisticTheory": "quantum_mechanics",
        "Physlib.Electromagnetism": "classical_fields",
        "Physlib.ClassicalFieldTheory": "classical_fields",
        "Physlib.Optics": "classical_fields",
        "Physlib.StatisticalMechanics": "statistical_mechanics",
        "Physlib.Thermodynamics": "statistical_mechanics",
        "Physlib.QFT": "quantum_field_theory",
        "Physlib.LatticeQFT": "quantum_field_theory",
        "Physlib.Particles": "quantum_field_theory",
        "Physlib.StringTheory": "quantum_field_theory",
        "Physlib.CondensedMatter": "condensed_matter",
        "Physlib.FluidDynamics": "fluid_dynamics",
        "Physlib.Cosmology": "cosmology",
    }, exclude=("Physlib.Meta",)),
    "quantuminfo": Lib("QuantumInfo", "https://github.com/leanprover-community/physlib",
                       "QuantumInfo", {
        "QuantumInfo": "quantum",
        "QuantumInfo.ClassicalInfo": "information",
    }),
}
LIB = LIBS["tcslib"]  # the one being read; set by main()


def ours(module: str) -> bool:
    """A module of the library, not one it imports."""
    return module == LIB.root or module.startswith(LIB.root + ".")


def topic_of(module: str) -> str:
    best = max((p for p in LIB.topics if module == p or module.startswith(p + ".")), key=len)
    return LIB.topics[best]


# ------------------------------------------------------------------ the graph
class Graph:
    def __init__(self, root: Path, path: Path | None = None):
        raw = json.loads((path or root / "dep_graph.json").read_text())
        mods = raw["modules"]
        # A graph read off the compiled terms (scripts/lean_dep_graph.py)
        # has every declaration; one read off `.ilean` files misses some.
        exact = self.exact = raw.get("exact", False)
        self.owners: dict[str, str] = raw.get("owners", {})
        self.imports = {m: v.get("directImports", []) for m, v in mods.items()}
        self.decl: dict[str, tuple[str, str, dict]] = {}  # name -> (module, raw, info)
        for m, v in mods.items():
            for raw, x in v["declarations"].items():
                self.decl[PRIV.sub("", raw)] = (m, raw, x)
        self._reach: dict[str, set[str]] = {}
        # The graph is read off `.ilean` files, and leaves out some
        # declarations (`ThreeSATToClique.Assignment`). Those of the
        # source are added, with no dependencies of their own beyond what
        # their text names (`refs`).
        # `@[simp]` lemmas, with the names in their statement: `simp` uses
        # them without naming them, so the graph does not have them.
        self.simp: dict[str, set[str]] = {}
        self.types: set[str] = set()  # structures, classes, inductives
        # What a definition is made of, transitively (`BoolToPM1` is
        # `boolToSign`): `simp` that unfolds it meets those, and their lemmas.
        self.unfolds: dict[str, set[str]] = {}
        # Instances, with the names in their type: like simp lemmas, they
        # are used without being named (`MeasureSpace (CoinTape n)` comes
        # from `coinTapeMeasure`), so the graph does not have them either.
        self.instances: dict[str, set[str]] = {}
        defs_src: dict[str, str] = {}
        heads: dict[str, str] = {}  # instance -> its class
        by_line: dict[tuple[str, int], str] = {
            (mm, x["startLine"] + 1): n for n, (mm, _, x) in self.decl.items()}
        for m in mods:
            f = root / (m.replace(".", "/") + ".lean")
            if ours(m) and f.is_file():
                for b in blocks(f.read_text()):
                    if b.qualified and b.qualified not in self.decl and not exact:
                        self.decl[b.qualified] = (m, b.qualified, {"startLine": b.line - 1, "deps": []})
                    head = _strip_comments(b.text)
                    d = _DECL.search(head)
                    if b.qualified and d and d.group(1) in ("structure", "class", "inductive"):
                        self.types.add(b.qualified)
                    if b.qualified and d and d.group(1) in ("def", "abbrev"):
                        defs_src[b.qualified] = head
                    inst = re.search(r"(?:^|\s)instance\b", head[: d.start(2)] if d else head)
                    if inst:
                        # An anonymous one is in the graph under the name Lean
                        # gave it, at its line.
                        name = b.qualified or next(
                            (by_line[(m, ln)] for ln in range(b.line, b.line + head.count("\n") + 1)
                             if (m, ln) in by_line), "")
                        sig = head[inst.end():].split(":=")[0].split(" where")[0]
                        if name:
                            toks = _IDENT.findall(sig.split(":", 1)[-1])
                            self.instances[name] = set(toks)
                            if toks:
                                heads[name] = toks[0]
                    if b.qualified and d and re.search(r"@\[[^\]]*\bsimp\b", head[: d.start(1)]):
                        sig = head[d.end(2):].split(":=")[0]
                        self.simp[b.qualified] = set(_IDENT.findall(sig))
        self._unfold_closure(defs_src)
        # Instances on types that are not the library's (TCSlib's `MeasurableSpace
        # (Matrix (Fin k) (Fin d) ℝ)`): no name of the library in their type, so
        # nothing above ties them to what uses them, and a graph read off `.ilean`
        # files does not have the use either. Each goes with what names the types it
        # is about (`Matrix`, `Fin`), or its class if it names none.
        self.orphans: dict[str, set[str]] = {}
        if not exact:
            tails = _tails(list(self.decl))
            for n, toks in self.instances.items():
                # (`instance (priority := low)` is not read here: its type is not found.)
                if n in heads and heads[n] != "priority" and not toks & tails:
                    need = {t for t in toks - {heads[n]} if t[:1].isupper()}
                    self.orphans[n] = need or {heads[n]}

    def _unfold_closure(self, defs_src: dict[str, str]) -> None:
        """For each definition, the TCSlib constants (types included) it is
        made of, transitively: the graph's references, and the names its
        source resolves to, Lean's way (its own namespaces, innermost first,
        then the root). The graph misses some in types: `MixedStrategy n`
        in finiteLowerValue."""
        direct = {}
        for n in defs_src:
            if n not in self.decl:
                continue
            refs_ = {r for d in self.decl[n][2]["deps"] if (r := self.resolve(d["name"]))}
            parts = n.split(".")[:-1]
            for t in set(_IDENT.findall(defs_src[n])):
                c = next((".".join(parts[:k] + [t]) for k in range(len(parts), -1, -1)
                          if ".".join(parts[:k] + [t]) in self.decl), None)
                if c:
                    refs_.add(c)
            refs_.discard(n)
            direct[n] = refs_
        for n in direct:
            seen, stack = set(), list(direct[n])
            while stack:
                x = stack.pop()
                if x not in seen:
                    seen.add(x)
                    stack += direct.get(x, ())
            self.unfolds[n] = seen

    def resolve(self, name: str) -> str | None:
        """A dependency's declaration: a constructor, projection or auxiliary
        definition belongs to the declaration whose name prefixes it."""
        name = PRIV.sub("", name)
        if name in self.owners:
            name = PRIV.sub("", self.owners[name])
        while name:
            if name in self.decl:
                return name
            if "." not in name:
                return None
            name = name.rsplit(".", 1)[0]
        return None

    def owner(self, name: str) -> str | None:
        """The declaration `name` itself is, or the one the graph folded it
        into. Unlike `resolve`, no prefix walk: with an exact graph a name
        that is neither is not ours (`Lorentz.Vector.Fintype.sum_sum_type`,
        as `attribute [-simp] Fintype.sum_sum_type` reads inside
        `namespace Lorentz.Vector`, is Mathlib's, not a field of `Vector`)."""
        if not self.exact:
            return self.resolve(name)
        name = PRIV.sub("", name)
        if name in self.owners:
            name = PRIV.sub("", self.owners[name])
        return name if name in self.decl else None

    def reach(self, mod: str) -> set[str]:
        if mod not in self._reach:
            seen, stack = set(), list(self.imports.get(mod, []))
            while stack:
                m = stack.pop()
                if m not in seen:
                    seen.add(m)
                    stack += self.imports.get(m, [])
            self._reach[mod] = seen
        return self._reach[mod]

    def index(self, table: str) -> tuple[dict[str, list[str]], dict[str, int], dict[str, list[str]]]:
        """For `simp` or `instances`: each identifier to the entries that
        mention it, each entry's place in the table, and each namespace to the
        entries in it. Scanning the whole table for every item, as before, took
        hours on a library of ten thousand declarations."""
        cache = self.__dict__.setdefault("_index", {})
        if table not in cache:
            by_token: dict[str, list[str]] = {}
            by_space: dict[str, list[str]] = {}
            order: dict[str, int] = {}
            for k, (entry, names) in enumerate(getattr(self, table).items()):
                order[entry] = k
                for t in names:
                    by_token.setdefault(t, []).append(entry)
                by_space.setdefault(entry.rsplit(".", 1)[0], []).append(entry)
            cache[table] = (by_token, order, by_space)
        return cache[table]

    def possible(self, name: str, dep: str) -> bool:
        """The graph is read off .ilean usage ranges, which sometimes credit a
        reference to the wrong declaration: keep only what Lean could allow,
        an earlier declaration of the same file or one of an imported module."""
        m, _, x = self.decl[name]
        dm, _, dx = self.decl[dep]
        if dm == m:
            return dx["startLine"] < x["startLine"]
        return dm in self.reach(m)

    def direct(self, name: str) -> list[str]:
        out: list[str] = []
        for d in self.decl[name][2]["deps"]:
            if ours(d["module"]):
                r = self.resolve(d["name"])
                if r and r != name and r not in out and self.possible(name, r):
                    out.append(r)
        return out

    def closure(self, names) -> set[str]:
        seen, stack = set(), list(names)
        while stack:
            n = stack.pop()
            if n not in seen:
                seen.add(n)
                stack += self.direct(n)
        return seen

    def topo(self, names) -> list[str]:
        names, out, done = set(names), [], set()

        def visit(n):
            if n in done:
                return
            done.add(n)
            for d in self.direct(n):
                if d in names:
                    visit(d)
            out.append(n)

        for n in sorted(names, key=lambda n: (self.decl[n][0], self.decl[n][2]["startLine"])):
            visit(n)
        return out

    def path(self, name: str) -> str:
        return self.decl[name][0].replace(".", "/") + ".lean"


# ------------------------------------------------------------ the file context
_CTX = re.compile(
    r"(?:open|variable|include|omit|universe|set_option|attribute|"
    r"(?:local|scoped)\s+(?:notation|infix|infixl|infixr|prefix|postfix|instance)|"
    r"notation|infix|infixl|infixr|prefix|postfix)\b"
)
_SCOPE = re.compile(
    r"(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable)\s+)*(namespace|section)\b\s*([\w.]*)"
)


@dataclass
class Scope:
    kind: str  # file | namespace | section
    name: str = ""
    noncomputable: bool = False
    context: list[str] = field(default_factory=list)


@dataclass
class Decl:
    line: int  # 1-based line of the first line of the chunk
    end: int
    text: str  # the chunk: doc comment, attributes, `... in` prefixes, declaration
    namespace: list[str]
    context: list[str]
    noncomputable: bool
    mutual: int = 0  # the `mutual` block it is in (1, 2, ... in the file), 0 if none


@dataclass
class GlobalAttr:
    """`attribute [instance] A B` outside any `in`, and not `local`/`scoped`:
    from there on it holds for the rest of the file and for every file that
    imports it. It is not file context for what follows; it belongs to the
    module of what it marks, so that importing that module brings it."""

    line: int
    attrs: str
    names: list[str]  # as written
    namespace: list[str]


_ATTR = re.compile(r"attribute\s*\[([^\]]*)\]\s*(.+)\Z", re.S)


def read_file(text: str, attrs_out: list[GlobalAttr] | None = None) -> list[Decl]:
    """Every declaration chunk of a file, with the context it was elaborated
    in. Global `attribute` commands go to `attrs_out`, not into the context."""
    scopes = [Scope("file")]
    out: list[Decl] = []
    blocks_seen = 0
    chunks = _chunks(text)
    for i, (line, chunk) in enumerate(chunks):
        end = (chunks[i + 1][0] - 1) if i + 1 < len(chunks) else len(text.splitlines())
        code = _strip_comments(chunk).strip()
        if not code:
            continue
        m = _SCOPE.match(code)
        if m:
            nc = "noncomputable" in code[: m.start(1)]
            scopes.append(Scope(m.group(1), m.group(2), nc or scopes[-1].noncomputable))
            continue
        if re.match(r"mutual\b", code):  # closed by an `end` of its own
            blocks_seen += 1
            scopes.append(Scope("mutual", str(blocks_seen), scopes[-1].noncomputable))
            continue
        if re.match(r"end\b", code):
            if len(scopes) > 1:
                scopes.pop()
            continue
        d = _DECL.search(code)
        anon = re.search(r"^(?:@\[[^\]]*\]\s*)*(?:\w+\s+)*instance\b", code, re.M)
        a = _ATTR.match(code)
        if (a and not d and not re.search(r"\bin\s*\Z", code)
                and not re.search(r"\b(local|scoped)\b", a.group(1))):
            if attrs_out is not None:
                attrs_out.append(GlobalAttr(line, " ".join(a.group(1).split()), a.group(2).split(),
                                            [s.name for s in scopes if s.kind == "namespace" and s.name]))
            continue
        if _META.search(code):
            # `open Lean Meta in @[positivity …] meta def evalX …`: a metaprogram,
            # neither a declaration we import nor context. Taken for an `open`,
            # it was chained in front of every later declaration of the file,
            # and each module declared it again.
            continue
        if not d and not anon and _CTX.match(code) and not re.search(r"\bin\s*\Z", code):
            # A file-wide `maxHeartbeats 0` (no limit) is not carried over: the
            # budget refuses it, and a proof that needs more says so by failing.
            if not re.match(r"set_option\s+(?:synthInstance\.)?maxHeartbeats\s+0\b", code):
                scopes[-1].context.append(code)
            continue
        if d and d.group(1) != "example" or anon:
            ns = [s.name for s in scopes if s.kind == "namespace" and s.name]
            out.append(Decl(line, end, chunk, ns, [c for s in scopes for c in s.context],
                            any(s.noncomputable for s in scopes),
                            int(scopes[-1].name) if scopes[-1].kind == "mutual" else 0))
    return out


def _split_context(stmt: str) -> tuple[str, str]:
    """A statement's leading `cmd in` lines, and the declaration after them."""
    lines = stmt.split("\n")
    k = 0
    while k < len(lines) - 1 and re.search(r"\bin\s*\Z", lines[k]):
        k += 1
    return "".join(l + "\n" for l in lines[:k]), "\n".join(lines[k:]).strip()


def merge_mutual(items: list[dict], groups: dict[str, tuple[str, int]]) -> list[dict]:
    """Declarations of one `mutual` block, one item: a node is one module, and
    they cannot be compiled apart. It is named after the first; the rest are
    declared in it, and what depends on them depends on it."""
    by_group: dict[tuple[str, int], list[dict]] = {}
    for it in items:
        g = groups.get(it["name"])
        if g and g[1]:
            by_group.setdefault(g, []).append(it)
    into: dict[str, str] = {}
    for members in by_group.values():
        if len(members) < 2:
            continue
        head = members[0]
        ctx, first = _split_context(head["statement"])
        parts = [first + " " + (head.get("proof") or head.get("body") or "")]
        for m in members[1:]:
            _, decl = _split_context(m["statement"])
            parts.append(join_body(decl, m.get("proof") or m.get("body") or ""))
            into[m["name"]] = head["name"]
        text = "mutual\n" + "\n".join(parts) + "\nend"
        # Kept as a statement and a body that join back to the block.
        stmt, body = text.split("\n", 1)[0] + "\n" + first, text[len("mutual\n" + first):].strip()
        head["statement"] = ctx + stmt
        head.pop("proof", None)
        head["body"] = body
        head["kind"] = "def" if head["kind"] == "theorem" else head["kind"]
        head["mutual"] = [m["name"] for m in members]
        names = set(head["mutual"])
        head["depends_on"] = list(dict.fromkeys(
            d for m in members for d in m["depends_on"] if d not in names))
    out = [it for it in items if it["name"] not in into]
    for it in out:
        it["depends_on"] = list(dict.fromkeys(into.get(d, d) for d in it["depends_on"]
                                              if into.get(d, d) != it["name"]))
    return out


# ------------------------------------------------------------- adaptations
# Proofs written for TCSlib's Lean and Mathlib (v4.25) that do not compile on
# ours, with the smallest change that makes them: (old, new) in the proof or
# body, each `old` occurring exactly once. The import records the item as
# adapted, with the diff. Each was checked with `lake env lean` against the
# modules of its dependencies.
ADAPT: dict[str, list[tuple[str, str]]] = {
    # PhysLib (Mathlib v4.34): our `simp` stops at `({ toFun := … } x).ofLp i`,
    # which is `x.val i` by definition.
    "Space.basis": [("      simp [norm_eq, PiLp.norm_eq_of_L2]}",
                     "      simp [norm_eq, PiLp.norm_eq_of_L2]\n      rfl}")],
    # The same stop, on `basis.repr p i`.
    "Space.apply_eq_basis_repr_apply": [("  simp [basis]", "  simp [basis]\n  rfl")],
    # simp no longer unfolds `boolToSign` to close `boolToSign true + boolToSign false = 0`.
    "BooleanAnalysis.sum_chiS": [("    simp [hi]\n", "    simp [hi, boolToSign]\n")],
    # `simpa` no longer sees through `leafRectangles` to `leafRectanglesAux`.
    "CommunicationComplexity.Deterministic.Protocol.leafRectangles_cover": [
        ("(by simpa using aux_cover", "(by simpa [leafRectangles] using aux_cover")],
    # `simp [rnDensity]` does not unfold it unapplied; the two sides are equal by definition.
    "CommunicationComplexity.integrable_rnDensity": [("  simpa [rnDensity] using\n", "  exact\n")],
    # `simpa` no longer sees `Fin.tail f` as `fun i => f i.succ`; `exact` does, by definition.
    "CommunicationComplexity.Deterministic.FiniteMessage.Protocol.completeTreeAlice_run": [
        ("simpa [Function.comp] using (Fin.cons_self_tail (fun i => query i x))",
         "exact Fin.cons_self_tail (fun i => query i x)")],
    # `convert` no longer closes `f (fun _ => false) = f (xor_vec ..)` by `rfl` itself.
    "BoolBLR.linear_bool_iff_character_aux_h_fx_1": [
        ("    convert (hf ( fun _ => false ) ( fun _ => false )) using 1;\n    simp +decide;\n",
         "    convert (hf ( fun _ => false ) ( fun _ => false )) using 1;\n    · rfl\n    simp +decide;\n")],
    # The same: `convert` leaves `V_sub (E_c E) = V_sub (univ \\ E)`, equal by definition.
    "dim_map_r_E": [("      convert ker_r_E E using 1\n", "      convert ker_r_E E using 1\n      rfl\n")],
    # simp now leaves `‖u‖ ^ 2` where it left `⟪u, u⟫_ℝ`.
    "CodingTheory.Johnson.orthProj_mem_orthogonal": [
        ("      rw [real_inner_self_eq_norm_sq, hu]; ring\n", "      rw [hu]; ring\n")],
    # `convert` leaves goals equal by definition, which it used to close.
    "BoolBLR.BLR_completeness_aux_h_lift_linear": [
        ("  convert BoolToPM1_xor ( f x ) ( f y ) using 1;\n",
         "  convert BoolToPM1_xor ( f x ) ( f y ) using 1 <;> try rfl\n")],
    "CodingTheory.Johnson.alpha_lt_one_of_hd1": [
        ("  convert h_sqrt_lt_one using 1\n  simp [Real.sqrt_one]",
         "  convert h_sqrt_lt_one using 1\n  · rfl\n  simp [Real.sqrt_one]")],
    # `rw` cannot reach the `range` under the binder; `simp only` can.
    "krawtchouk_generating_function": [
        ("rw [ Finset.range_eq_Ico, Finset.sum_Ico_Ico_comm ];",
         "simp only [Finset.range_eq_Ico]; rw [ Finset.sum_Ico_Ico_comm ];")],
    # As in orthProj_mem_orthogonal: simp already leaves `‖w‖ ^ 2`.
    "CodingTheory.Johnson.normalized_orthProj_injective": [
        ("rw [real_inner_self_eq_norm_sq, hw]; ring", "rw [hw]; ring")],
    # The measure on the product is `volume` on one side, `Measure.pi` on the other.
    "CommunicationComplexity.FiniteProbabilitySpace.integral_comp_eval": [
        ("  simpa [ν, hmap.map_eq] using h1", "  simpa [ν, hmap.map_eq, MeasureTheory.volume_pi] using h1")],
    # `BilinForm.Nondegenerate` was "separating on the left"; it is now both
    # sides, and for a finite free module the left side gives it.
    "sym_form_sub_nondegenerate": [
        (":= by\n      intro v hv\n",
         ":= by\n      refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_\n      intro v hv\n")],
    # `SimpleGraph.symm` and `.loopless` are now `Std.Symm` and `Std.Irrefl`,
    # structures around the functions they were.
    "ThreeSATToClique.toCliqueGraph": [
        ("  symm u v := by\n", "  symm := ⟨fun u v => by\n"),
        ("exact ⟨hne.symm, by rwa [literalsConflict_symm] at hnc⟩\n",
         "exact ⟨hne.symm, by rwa [literalsConflict_symm] at hnc⟩⟩\n"),
        ("  loopless u := by simp", "  loopless := ⟨fun u => by simp⟩")],
    "NAEtoColor.ReductionGraph": [("  symm _ _ h := ⟨h.1.symm, h.2.symm⟩", "  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩"),
         ("  loopless := fun _ h => h.1 rfl", "  loopless := ⟨fun _ h => h.1 rfl⟩")],
    "SATtoColor.ReductionGraph": [("  symm _ _ h := ⟨h.1.symm, h.2.symm⟩", "  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩"),
         ("  loopless := fun _ h => h.1 rfl", "  loopless := ⟨fun _ h => h.1 rfl⟩")],
    # `convert` leaves `fc ^ 3 = fc ^ 2 * expectation ..`, where `fourier_coeff`
    # is that expectation by definition.
    "BoolBLR.triple_expectation_eq_cube_fourier": [
        ("  simp +decide only [Finset.sum_div, Finset.mul_sum _ _ _, mul_div]\n",
         "  simp +decide only [Finset.sum_div, Finset.mul_sum _ _ _, mul_div]\n  all_goals (rw [pow_succ]; rfl)\n")],
    # The simp before it now does all of it, and a simp with nothing to do fails.
    "orth_inter_eq_orth_sub_image": [
        ("  simp +decide [ symB, LinearMap.BilinForm.IsOrtho ];\n",
         "  try simp +decide [ symB, LinearMap.BilinForm.IsOrtho ];\n")],
    # simp no longer proves `castSucc` injective on its own to use card_image_of_injective.
    "Bonami.degree_avgLast": [("simp_all +decide [Finset.card_image_of_injective, Function.Injective]", "simp_all +decide [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]")],
    "Bonami.degree_diffLast": [("simp_all +decide [Finset.card_image_of_injective, Function.Injective]", "simp_all +decide [Finset.card_image_of_injective _ (Fin.castSucc_injective _)]")],
    # `simpa` no longer sees `f - g` as `fun x => f x - g x`.
    "CommunicationComplexity.variational_integral_mul_le_integral_klFun_add_cgf": [
        ("    simpa [mul_sub, mul_assoc, mul_left_comm, mul_comm] using h1.sub h2\n",
         "    convert h1.sub h2 using 2 with x\n    simp only [Pi.sub_apply]; ring\n")],
    # As sym_form_sub_nondegenerate.
    "symB_nondegenerate": [(":= by\n  intro u hu\n",
                            ":= by\n  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft ?_\n  intro u hu\n")],
    # `open Matrix` in front of it, and Mathlib now has a `Matrix.zpow_neg` too.
    "jl_failure_bound_of_dim": [("rw [zpow_neg, zpow_ofNat]", "rw [_root_.zpow_neg, zpow_ofNat]")],
    # simp leaves the two sides with different `Decidable` instances; equal by definition.
    "SATtoColor.sat3Coloring_litNode": [("| .pos v => simp [sat3Coloring, SatisfiesLiteral]",
                                         "| .pos v => simp [sat3Coloring, SatisfiesLiteral]; rfl")],
    # The simp before it now does what this one did, and a simp with nothing to do fails.
    "ErrorCorrectingCodes.Codeword.prob_leq_ball_size": [("      simp at h_G'inS'\n", "      try simp at h_G'inS'\n")],
    # `convert` leaves instance equalities (`instAddCommGroup = ..toAddCommGroup`)
    # it used to close.
    "bernoulli_mgf_bound_step1": [("  convert h using 1\n  field_simp\n  ring", "  convert h using 1 <;> try rfl\n  field_simp\n  ring")],
    # `convert` leaves `uf.mergeAll (x :: S) = ..`, equal by definition, and
    # aesop no longer proves the other; each gets what closes it.
    "Kruskal.reduce_to_rest": [
        ("      · convert ih (uf.merge x.u x.v) _ using 1\n        unfold UF.merge; aesop\n",
         "      · convert ih (uf.merge x.u x.v) _ using 1\n        all_goals first | rfl | (unfold UF.merge; simp [hred])\n")],
    # simp no longer unfolds `BoolToPM1` (`boolToSign`) to finish the four cases.
    "BoolBLR.BLR_accept_prob_pm1_aux_h_eq": [
        ("cases h' : f y <;> simp_all +decide [ lift_pm1 ];",
         "cases h' : f y <;> simp_all +decide [ lift_pm1 ] <;> norm_num [BooleanAnalysis.boolToSign] at *;"),
        ("cases h'' : f ( xor_vec x y ) <;> simp_all +decide [ lift_pm1 ];",
         "cases h'' : f ( xor_vec x y ) <;> simp_all +decide [ lift_pm1 ] <;> norm_num [BooleanAnalysis.boolToSign] at *;")],
    # `BilinForm.finrank_orthogonal` no longer takes `IsRefl`.
    "dim_orth_inter": [("LinearMap.BilinForm.finrank_orthogonal a_1 a W", "LinearMap.BilinForm.finrank_orthogonal a_1 W")],
    "finrank_sym_orth": [("      (symB_isRefl (n:=n) (p:=p))\n", "")],
    # As bernoulli_mgf_bound_step1: instance equalities left by `convert`.
    "bernoulli_mgf_bound_step2": [("  convert h using 1\n  field_simp\n  ring", "  convert h using 1 <;> try rfl\n  field_simp\n  ring")],
    "taylorAux_hasDerivAt": [("  convert h5 using 1\n  field_simp\n  ring", "  convert h5 using 1 <;> try rfl\n  field_simp\n  ring")],
    # On its own module (not the REPL's whole library) the closing simps run
    # past a million heartbeats; the degree-0 case is spelled out: S = ∅.
    "Bonami.degree_zero_const": [
        ("  by_cases h : BooleanAnalysis.fourierCoeff f S = 0 <;> simp +decide [ h ];\n"
         "  specialize hf S h;\n"
         "  simp_all +singlePass [ Finset.card_eq_zero ] ;",
         "  by_cases h : BooleanAnalysis.fourierCoeff f S = 0\n"
         "  · simp only [h, zero_mul]\n"
         "  have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hf S h))\n"
         "  subst hS\n"
         "  simp [BooleanAnalysis.chiS]")],
    # simp now leaves `weight p ≤ t ↔ (support p).card ≤ t`, equal by definition.
    "card_pauliErrorsLe": [("    exact Nat.lt_succ_iff.symm;\n", "    exact Iff.rfl;\n")],
    # `Matrix` has its own `Fintype` now, which `Fintype.card_fun` does not match;
    # the count goes through the function type it is.
    "ErrorCorrectingCodes.Codeword.gv_bound": [
        ("    simp only [Matrix, Fintype.card_fun, Fintype.card_fin]; ring\n",
         "    rw [show Fintype.card (Matrix (Fin n) (Fin k) α) = Fintype.card (Fin n → Fin k → α) from\n"
         "      Fintype.card_congr (Equiv.refl _)]\n    simp only [Fintype.card_fun, Fintype.card_fin]; ring\n")],
    # `deriving Fintype` fails on our Mathlib for any enumeration (its own
    # proof rewrites with `Finset.mem_mk`, which no longer matches): the
    # instance is written out instead, after the type.
    "PauliBasis": [("deriving DecidableEq, Fintype, Inhabited", "deriving DecidableEq, Inhabited"),
                   ("", "\n\ninstance PauliBasis.instFintype : Fintype PauliBasis :=\n  ⟨{.I, .X, .Y, .Z}, by intro x; cases x <;> decide⟩")],
    # (Its constructors are on the line of its name, so all of it is in the
    # statement; they move to the body, where the instance follows them.)
    "PauliNZ": [("inductive PauliNZ | X | Y | Z\nderiving DecidableEq, Fintype, Inhabited", "inductive PauliNZ"),
                ("", "| X | Y | Z\nderiving DecidableEq, Inhabited\n\n"
                     "instance PauliNZ.instFintype : Fintype PauliNZ :=\n  ⟨{.X, .Y, .Z}, by intro x; cases x <;> decide⟩")],
    # CSLib. `open Nat` now brings the totient's notation `φ`, so a bound `φ` does not parse.
    "Cslib.ωSequence.strictMono_of_infinite": [
        ("∃ φ : ℕ → ℕ, StrictMono φ ∧ range φ = ns", "∃ f : ℕ → ℕ, StrictMono f ∧ range f = ns")],
    # EconCSLib (Lean v4.30). simp now closes the goal that `omega` finished.
    "GameTree.size_pos": [
        ("| Node _ _ _ => simp [size]; omega",
         "| Node _ _ _ => simp [size] <;> omega"),
    ],
    # simp no longer rewrites `Function.update f a v a` for a dependent `f`; the lemma does.
    "ExtensiveGame.BehaviorProfile.deviate_same": [
        ("  simp [ExtensiveGame.BehaviorProfile.deviate]\n",
         "  unfold ExtensiveGame.BehaviorProfile.deviate\n  exact Function.update_self ..\n"),
    ],
    # `simp only [TT, Set.mem_setOf_eq]` no longer unfolds the membership; `show` states it.
    "TT.inhabited": [
        ("simp only [TT, Set.mem_setOf_eq]",
         "show ∑ j : Fin n, ((if j = 0 then Fin.last l else 0 : Fin (l+1)) : ℕ) = l"),
    ],
    # The hypothesis is already in simp normal form, and simp that changes nothing fails.
    "index_split_existence": [
        ("    simp at i₀_in_S\n    change",
         "    try simp at i₀_in_S\n    change"),
    ],
    # simp now leaves `f + g` where the goal has `fun x => f x + g x`; equal by definition.
    "pushTowardsZ_continuous": [
        ("simpa [pushTowardsZ] using hterm1.add hterm2",
         "exact hterm1.add hterm2"),
    ],
    # simp no longer folds the inner `if` with the same condition, so `rfl` cannot close it.
    "Auction.FirstPrice.game_eq_toStrategicGame": [
        ("split_ifs <;> rfl",
         "split_ifs <;> simp_all"),
    ],
    # `simpa` no longer turns `Fintype.card J` into `#univ`; `Finset.card_univ` does.
    "Loomis.loomis_value_eq_aux": [
        ("(by simpa using hcardJ)",
         "(Finset.card_univ.trans hcardJ)"),
        ("(by simpa using hcardI)",
         "(Finset.card_univ.trans hcardI)"),
    ],
    # simp leaves a composition `(fun f => f j) ∘ Prod.snd` unless told to unfold it.
    "BayesianSingleItemAuction.profileSplitMeasurableEquiv": [
        ("simpa [reportProfile, hji] using",
         "simpa [reportProfile, hji, Function.comp_def] using"),
    ],
    # `native_decide` is refused here (it trusts compiled code); norm_num checks the same arithmetic.
    "VNM.NotIndependent.not_independent": [
        ("constructor <;> native_decide",
         "constructor <;> norm_num [L₁, L₂]"),
        ("left; native_decide",
         "left; norm_num [L₁, N]"),
    ],
    # simp no longer evaluates a dependent `Function.update` at a point; the two lemmas do.
    "MatrixGame.exists_strategic_game_nash_equilibrium": [
        ("(A.toMixedProfile xx yy) 0 s') 0\n                = EconCSLib.StrategicGame.pureToMixed s' := by\n      simp [EconCSLib.StrategicGame.deviateMixed, Function.update]",
         "(A.toMixedProfile xx yy) 0 s') 0\n                = EconCSLib.StrategicGame.pureToMixed s' := by\n      simp only [EconCSLib.StrategicGame.deviateMixed]\n      first\n        | exact Function.update_self ..\n        | exact Function.update_of_ne (by decide) _ _"),
        ("(A.toMixedProfile xx yy) 0 s') 1\n                = yy := by\n      simp [EconCSLib.StrategicGame.deviateMixed, Function.update]",
         "(A.toMixedProfile xx yy) 0 s') 1\n                = yy := by\n      simp only [EconCSLib.StrategicGame.deviateMixed]\n      first\n        | exact Function.update_self ..\n        | exact Function.update_of_ne (by decide) _ _"),
        ("(A.toMixedProfile xx yy) 1 s') 0\n                = xx := by\n      simp [EconCSLib.StrategicGame.deviateMixed, Function.update]",
         "(A.toMixedProfile xx yy) 1 s') 0\n                = xx := by\n      simp only [EconCSLib.StrategicGame.deviateMixed]\n      first\n        | exact Function.update_self ..\n        | exact Function.update_of_ne (by decide) _ _"),
        ("(A.toMixedProfile xx yy) 1 s') 1\n                = EconCSLib.StrategicGame.pureToMixed s' := by\n      simp [EconCSLib.StrategicGame.deviateMixed, Function.update]",
         "(A.toMixedProfile xx yy) 1 s') 1\n                = EconCSLib.StrategicGame.pureToMixed s' := by\n      simp only [EconCSLib.StrategicGame.deviateMixed]\n      first\n        | exact Function.update_self ..\n        | exact Function.update_of_ne (by decide) _ _"),
    ],
    # QuantumInfo. The aesop rule set `Commutes` is declared by a metaprogram
    # (`declare_aesop_rule_sets`), which is not imported; the rules added to it
    # after this lemma go, and with them only what the `commutes` tactic finds.
    "HermitianMat.inv_zpow": [
        ("\n\nadd_aesop_rules safe norm (rule_sets := [Commutes])\n"
         "  [mat_zero, mat_one, mat_smul, mat_add, mat_sub, mat_neg, mat_pow, mat_zpow, mat_inv]", "")],
    # A binder with no type, `{α}`, is a `Sort` our Lean does not narrow to `Type`
    # before it looks for `Star α` (the search runs out); PhysLib's Lean does. The
    # type it has there is written out: what is declared is the same. (The
    # same for the simp lemma after it.)
    "instRCLikeIsMaximalSelfAdjoint": [("{α} [RCLike α]", "{α : Type*} [RCLike α]")],
    "IsMaximalSelfAdjoint.RCLike_selfadjMap": [("{α} [RCLike α]", "{α : Type*} [RCLike α]")],
    # Our Mathlib has `Matrix.traceLeft`, `Matrix.traceRight` noncomputable, and
    # refuses to compile what is made of them.
    "HermitianMat.traceLeft": [("def HermitianMat.traceLeft", "noncomputable def HermitianMat.traceLeft")],
    "HermitianMat.traceRight": [("def HermitianMat.traceRight", "noncomputable def HermitianMat.traceRight")],
    # TCSlib again: the roots left out on 10-08, each checked with `lean` against
    # the modules of its dependencies.
    # simp now turns `Set.toFinset {x | p x}` into a `Finset.filter`, which breaks the route
    # through toFinset and subtypes: the count of nonzero symbols goes through `univ.erase
    # 0`; the map into the ball and the count by distance compare the filters point by
    # point, by the same bijection (`sub a c`); a `dsimp` and a `simp` with nothing left to
    # do are made `try`.
    'ErrorCorrectingCodes.Codeword.hamming_ball_size': [
        ('      rw [toFinset_card]\n      simp\n',
         '      have h0 : α_nonzero = Finset.univ.erase 0 := by ext x; simp [α_nonzero]\n      rw [h0, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]\n'),
        ('      rw[toFinset]\n      simp [hammingDist]\n      have : (filter (fun i => i ∈ a.fst) Finset.univ).card = d := by\n',
         '      rw [Set.mem_toFinset, Set.mem_setOf_eq]\n      have hcard : (Finset.univ.filter (fun i => i ∈ a.fst)).card = d := by\n'),
        ("      rw[← this]\n      rw[← Fintype.card_subtype]\n      apply Fintype.card_of_subtype\n      simp\n      intros x\n      constructor\n      · intro hx\n        push_neg\n        refine dite_ne_right_iff.mpr ?_\n        use hx\n        have : ↑(a.snd ⟨x, hx⟩) ∈  α_nonzero := by\n          exact coe_mem (Sigma.snd a { val := x, property := hx })\n        simp[α_nonzero] at this\n        exact this\n      · intros hx\n        simp[f'] at hx\n        rcases hx with ⟨h₁, h₂⟩\n        exact h₁\n",
         "      rw [← hcard]\n      unfold hammingDist\n      congr 1\n      ext x\n      simp only [Finset.mem_filter, Finset.mem_univ, true_and]\n      by_cases hx : x ∈ a.fst\n      · have hmem := (a.snd ⟨x, hx⟩).2\n        simp only [α_nonzero, Set.mem_toFinset, Set.mem_setOf_eq] at hmem\n        simp [f', zero, hx, hmem]\n      · simp [f', zero, hx]\n"),
        ("          dsimp[f_b, f']\n",
         "          try dsimp[f_b, f']\n"),
        ('          simp\n        constructor\n',
         '          ext i\n          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_setOf_eq]\n          exact Iff.rfl\n        constructor\n'),
        ("      simp[a₁, a₂, f, f', S, d_comb]\n      funext x\n",
         '      funext x\n'),
        ('\n      by_cases h_x : b x = 0\n',
         '      by_cases h_x : b x = 0\n'),
        ("      · simp\n        intro h'\n        rw[h_x]\n      · simp\n        intro h'\n        by_contra h_x\n        have h_xb : x ∈ toFinset {i | ¬b i = 0} := by\n          apply Set.mem_toFinset.2\n          simp\n          contrapose h_x\n          simp at h_x\n          simp\n          rw[h_x]\n        (expose_names; exact h_x_1 h')\n",
         "      · have hx : x ∉ a₁ := by simp [a₁, h_x]\n        simp [f', hx, h_x]\n      · have hx : x ∈ a₁ := by simp [a₁, h_x]\n        simp [f', hx, a₂]\n"),
        ('    let f : Codeword n α → Codeword n α := fun x ↦ sub x c\n    apply Finset.card_bij (fun a _ ↦ f a)\n    simp [toFinset]\n    · intros a ha\n      dsimp [hamming_distance, sub] at *\n      rw[hammingDist_eq_hammingNorm] at ha\n      exact ha\n    · intros a b ha hb hfab\n      simp [toFinset] at *\n',
         '    apply Finset.card_bij (fun a _ ↦ sub a c)\n    · intro a ha\n      rw [Set.mem_toFinset, Set.mem_setOf_eq] at ha ⊢\n      unfold hamming_distance at ha ⊢\n      rw [← ha, hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]\n      congr 1; ext i; simp [sub, zero]; try ring\n    · intro a _ b _ hab\n'),
        ('      apply funext_iff.1 at hfab\n      specialize hfab i\n      simp[f] at hfab\n      exact hfab\n    · intros b hb\n      use add b c\n      simp [toFinset, hamming_distance] at *\n      constructor\n      · rw[hammingDist_eq_hammingNorm]\n        have : add b c - c = b := by ext i; simp\n        rw[this]\n        exact hb\n      · ext i\n        simp[f]\n\n\n\n',
         '      have := congrFun hab i\n      simpa [sub] using this\n    · intro b hb\n      refine ⟨add b c, ?_, ?_⟩\n      · rw [Set.mem_toFinset, Set.mem_setOf_eq] at hb ⊢\n        unfold hamming_distance at hb ⊢\n        rw [← hb, hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]\n        congr 1; ext i; simp [add, zero]\n      · ext i; simp [sub, add]\n')],
    # simp now leaves `x ≤ n` where it left `x < n + 1`, so the conversion is `try`.
    'ErrorCorrectingCodes.Codeword.hamming_ball_size_asymptotic_upper_bound': [
        ('      apply Nat.lt_succ.1 at hx\n      rw[div_pow, mul_pow]\n',
         '      try apply Nat.lt_succ.1 at hx\n      rw[div_pow, mul_pow]\n')],
    # `convert` leaves `(pauliOp E x).ofLp = pauliMatrix E *ᵥ x.ofLp`, equal by definition,
    # which it used to close; and simp now leaves the inner product as `inner ℂ z x` where
    # it gave the sum, which `PiLp.inner_apply` unfolds.
    'error_subspaces_orthogonal': [
        ('      convert h_adj ( pauliMatrix E ) x ( pauliOp F y ) using 1;\n',
         '      convert h_adj ( pauliMatrix E ) x ( pauliOp F y ) using 1 <;> rfl\n'),
        ('          simpa [ mul_comm ] using congr_arg Star.star hz\n',
         '          simpa [ PiLp.inner_apply, mul_comm ] using congr_arg Star.star hz\n')],
    # `Matrix.invertibleOfLeftInverse` is gone; the general one, for Dedekind-finite
    # monoids, covers matrices.
    'error_sphere_dimension': [
        ('            exact Matrix.invertibleOfLeftInverse _ _ h_inv\n',
         '            exact _root_.invertibleOfLeftInverse _ _ h_inv\n')],
    # `convert` leaves `S_M S (E_c M) = S ⊓ V_sub (E_c M)` and `S_perp_M S M = sym_orth S ⊓
    # V_sub M`, equal by definition.
    'g_expansion': [
        ('      rw [ h_g, h_dim_map, tsub_tsub ];\n',
         '        rfl\n      rw [ h_g, h_dim_map, tsub_tsub ];\n'),
        ("          refine' h_dim_S_M ▸ Submodule.finrank_mono _;\n",
         "            rfl\n          refine' h_dim_S_M ▸ Submodule.finrank_mono _;\n")],
    # The closing simps no longer reach the last `exact`: that `S_M S M ⊓ S_M S (E_c M) = ⊥`
    # (a vector supported on both M and its complement is zero) is proved directly.
    'dim_S_M_add_dim_S_M_c_le_dim_S': [
        ("      simp +decide [ S_M ];\n      simp +decide [ Submodule.eq_bot_iff, V_sub ];\n      simp_all +decide [ E_c, funext_iff ];\n      exact fun a b ha ha' ha'' => ⟨ fun i => if hi : i ∈ M then ha'' i hi |>.1 else ha' i hi |>.1, fun i => if hi : i ∈ M then ha'' i hi |>.2 else ha' i hi |>.2 ⟩\n",
         '      have hbot : S_M S M ⊓ S_M S (E_c M) = ⊥ := by\n        rw [eq_bot_iff]\n        intro v hv\n        rw [Submodule.mem_bot]\n        have h1 : ∀ i ∉ M, v.1 i = 0 ∧ v.2 i = 0 := hv.1.2\n        have h2 : ∀ i ∉ E_c M, v.1 i = 0 ∧ v.2 i = 0 := hv.2.2\n        have h3 : ∀ i, v.1 i = 0 ∧ v.2 i = 0 := fun i => by\n          by_cases hi : i ∈ M\n          · exact h2 i (by simp [E_c, hi])\n          · exact h1 i hi\n        exact Prod.ext (funext fun i => (h3 i).1) (funext fun i => (h3 i).2)\n      simp [hbot]\n')],
    # A `simp_all` with nothing to do fails, so it is `try`; and `h_zero` stays an equation
    # on the subtype, taken to the underlying pair with `congrArg Subtype.val`.
    'g_le_two_card_C': [
        ("          by_cases hi' : i ∈ C <;> simp_all +decide [ Subtype.ext_iff ];\n          exact ⟨ by simpa [ hi' ] using congr_fun h_zero.1 i, by simpa [ hi' ] using congr_fun h_zero.2 i ⟩\n",
         "          by_cases hi' : i ∈ C <;> try simp_all +decide [ Subtype.ext_iff ];\n          have hz := congrArg Subtype.val h_zero\n          simp only [ZeroMemClass.coe_zero, Prod.mk_eq_zero] at hz\n          exact ⟨ by simpa [ hi' ] using congr_fun hz.1 i, by simpa [ hi' ] using congr_fun hz.2 i ⟩\n")],
    # `convert` now also leaves `g S (univ \ A) = g S (E_c A)`, where `E_c A` is `Aᶜ`.
    'two_disjoint_correctable_sets_bound_logical_dimension': [
        ('        rw [ Nat.mul_sub_left_distrib ];\n',
         '        · simp [E_c, Finset.compl_eq_univ_sdiff]\n        rw [ Nat.mul_sub_left_distrib ];\n')],
    # The parity-vs-product induction no longer goes through: `simp_all` leaves the insert
    # case and a stray `Fin n` goal. It is spelled out with `prod_insert`, `filter_insert`
    # and `card_insert_of_notMem`, cases on the parity.
    'BoolBLR.fourier_coeff_le_of_far_from_linear': [
        ('      funext x; simp [lift_pm1, char_S];\n',
         '      funext x; simp only [lift_pm1, char_S];\n'),
        ('      induction S using Finset.induction <;> try simp_all +decide ;\n      · by_cases h : x ‹_› <;> simp_all +decide [ Finset.filter_insert ];\n        · cases Nat.mod_two_eq_zero_or_one ( Finset.card ( Finset.filter ( fun i => x i = true ) ‹_› ) ) <;> simp_all +decide [ Nat.add_mod ];\n          · simp only [BooleanAnalysis.chiS, Finset.prod_insert ‹_ ∉ _›, ‹x _ = true›,\n                       BooleanAnalysis.boolToSign_true] ; ring\n          ·\n            simp only [BooleanAnalysis.chiS, Finset.prod_insert (‹_›), ‹x _ = true›,\n                       BooleanAnalysis.boolToSign_true] at *\n            linarith\n        · simp only [BooleanAnalysis.chiS, Finset.prod_insert ‹_ ∉ _›, ‹x _ = false›,\n                     BooleanAnalysis.boolToSign_false] ; ring\n',
         '      induction S using Finset.induction with\n      | empty => simp [BooleanAnalysis.chiS, BooleanAnalysis.boolToSign]\n      | insert a s ha ih =>\n        simp only [BooleanAnalysis.chiS] at ih ⊢\n        rw [Finset.prod_insert ha, ← ih, Finset.filter_insert]\n        by_cases hx : x a = true\n        · rw [if_pos hx, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]\n          rcases Nat.mod_two_eq_zero_or_one (s.filter (fun i => x i = true)).card with h | h <;>\n            simp [h, Nat.add_mod, hx, BooleanAnalysis.boolToSign]\n        · simp [hx, BooleanAnalysis.boolToSign]\n')],
    # `convert` leaves instance equalities (`Real.instLE = Real.instPreorder.toLE`) that it
    # used to close.
    'BoolBLR.BLR_soundness_via_fourier': [
        ('    convert Finset.sum_le_sum fun S _ => (BLR_soundness_via_fourier_aux_h_bound f ε hfar) S using 1 ; rw [ ← Finset.sum_mul _ _ _ ] ; simp_all only [one_mul, (BLR_soundness_via_fourier_aux_hparseval f)];',
         '    convert Finset.sum_le_sum fun S _ => (BLR_soundness_via_fourier_aux_h_bound f ε hfar) S using 1 <;> first | rfl | (rw [ ← Finset.sum_mul _ _ _ ] ; simp_all only [one_mul, (BLR_soundness_via_fourier_aux_hparseval f)])')],
    # `convert` leaves `uf.mergeAll [] a = ..` and `uf.mergeAll (e :: l) = (uf.merge
    # ..).mergeAll l`, equal by definition, which it used to close.
    'Kruskal.mergeAll_iff_reach': [
        ('  · convert huf a b using 1; simp +decide [Reach]\n',
         '  · convert huf a b using 1 <;> try rfl\n    simp +decide [Reach]\n'),
        ('    · simp +decide [List.append_assoc]\n',
         '    · rfl\n    · simp +decide [List.append_assoc]\n')],
    # The same: `mergeAll [e]` is `merge e.u e.v` by definition, so `exact` does what
    # `convert` did.
    'Kruskal.uf_exchange': [
        ('      convert mergeAll_iff_reach uf base [e] huf using 1\n',
         '      exact mergeAll_iff_reach uf base [e] huf\n')],
    # As mergeAll_iff_reach, for each `convert`; and `simp_all` now first rewrites `he` to
    # `¬Reach base e.u e.v` through `huf`, so the weight bound it was given is passed to
    # `linarith` directly.
    'Kruskal.processEdges_optimal': [
        ('                (e :: S.erase e) from by grind) using 1 :\n',
         '                (e :: S.erase e) from by grind) using 1 <;> try rfl :\n'),
        ('          convert hp2.trans ‹_› using 1\n',
         '          convert hp2.trans ‹_› using 1 <;> try rfl\n'),
        ('              convert mergeAll_iff_reach uf base [e] huf a b using 1)\n',
         '              exact mergeAll_iff_reach uf base [e] huf a b)\n'),
        ('        linarith [totalWeight_erase S e heS]\n',
         '        linarith [totalWeight_erase S e heS, processEdges_take_weight (e := e) (rest := edges) (uf := uf)\n          (fun h => he ((huf _ _).1 h))]\n'),
        ('          · refine hf.trans ?_; convert hSspan using 1\n',
         '          · refine hf.trans ?_; convert hSspan using 1 <;> try rfl\n'),
        ("          (by convert mergeAll_iff_reach uf base [e] huf using 1) S' hS'sub hS'span\n",
         "          (mergeAll_iff_reach uf base [e] huf) S' hS'sub hS'span\n"),
        ('        linarith [totalWeight_erase S f hfS, hsorted.1 f hfedges]',
         '        linarith [totalWeight_erase S f hfS, hsorted.1 f hfedges, processEdges_take_weight (e := e) (rest := edges) (uf := uf)\n          (fun h => he ((huf _ _).1 h))]')],
    # `convert` leaves `edges = [] ++ edges`, equal by definition.
    'Kruskal.mergeAll_init_iff': [
        ('  intro a b; constructor <;> intro h <;> simp_all +decide [Reach]\n',
         '  · rfl\n  intro a b; constructor <;> intro h <;> simp_all +decide [Reach]\n')],
    # `gaussianReal_map_const_mul` writes the variance with `NNReal.mk`, the statement with
    # `⟨_, _⟩`: equal by definition, which simp no longer closes.
    'map_const_mul_gaussian': [
        ('  simp',
         '  simp only [mul_zero]\n  rfl')],
    # `⟨a, h⟩ * σ` in the statement elaborates as a subtype where `ℝ≥0` is expected, so
    # `push_cast` cannot see through it; the goal in ℝ is stated with `show` (equal by
    # definition).
    'sum_scaled_iid_gaussian_map': [
        ('    push_cast\n    simp\n',
         '    show (0 : ℝ) = 0 * (σ₀ : ℝ)\n    ring\n'),
        ('    push_cast\n',
         "    show x j₀ ^ 2 * (σ₀ : ℝ) + (∑ j ∈ s', x j ^ 2) * σ₀ = (∑ j ∈ insert j₀ s', x j ^ 2) * σ₀\n")],
    # As sum_scaled_iid_gaussian_map: `rw [gaussianReal_ext_iff]` finds no match on the
    # anonymous-constructor variance; `congr 1`, then the variance in ℝ stated with `show`.
    'jl_concentration_single_via_chi_squared': [
        ('    rw [gaussianReal_ext_iff]\n    refine ⟨rfl, ?_⟩\n',
         '    congr 1\n'),
        ('    push_cast\n    rw [← hxnorm_sq]\n',
         '    show (∑ j, x j ^ 2) * (1 / (k : ℝ)) = ‖x‖ ^ 2 / k\n    rw [← hxnorm_sq]\n'),
        ('    rw [gaussianReal_ext_iff]\n    refine ⟨by ring, ?_⟩\n',
         '    congr 1\n'),
        ('    push_cast\n',
         '    show (1 / ‖x‖) ^ 2 * (‖x‖ ^ 2 / k) = 1 / (k : ℝ)\n')],
    # `simp only [Finset.mem_filter, ..] at hj` no longer opens the membership (it goes
    # through `SetLike` now); `Finset.mem_filter.mp` does.
    'CommunicationComplexity.Internal.uniformApprox_approx': [
        ('    obtain ⟨hlo, hhi⟩ := (invCdf_eq_iff p _ hlt i).mp hj\n',
         '    obtain ⟨hlo, hhi⟩ := (invCdf_eq_iff p _ hlt i).mp (Finset.mem_filter.mp hj).2\n')],
    # A probability measure no longer gives `Nonempty Ω` by instance, the lemma does; and
    # `simpa` no longer turns `volume.real` on `CoinTape n` into `(uniformOn univ
    # _).toReal`: `measureReal_def`, then `exact`.
    'CommunicationComplexity.Internal.single_coin_approx': [
        ('  set k := Fintype.card Ω with hk_def\n',
         '  haveI : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure (volume : Measure Ω)\n  set k := Fintype.card Ω with hk_def\n'),
        ('    simpa [N, Set.mem_preimage] using\n      uniformOn_univ_measureReal_eq_card_filter\n',
         '    rw [measureReal_def]\n    exact uniformOn_univ_measureReal_eq_card_filter\n')],
    # Two instance paths to `volume` (`FiniteProbabilitySpace`, and the product's
    # `MeasureSpace`) are equal by definition but no longer meet syntactically: `erw` and
    # `exact` where `rw`, `simpa` and `linarith` matched them.
    'CommunicationComplexity.Internal.product_coin_approx': [
        ('    rw [hunion, FiniteProbabilitySpace.measureReal_iUnion_fintype _ hdisj]\n',
         '    rw [hunion]; erw [FiniteProbabilitySpace.measureReal_iUnion_fintype _ hdisj]\n'),
        ('    simpa using FiniteProbabilitySpace.measureReal_prod\n',
         '    exact FiniteProbabilitySpace.measureReal_prod\n'),
        ("    rw [hS, FiniteProbabilitySpace.measureReal_iUnion_fintype _ hdisj']\n",
         "    rw [hS]; erw [FiniteProbabilitySpace.measureReal_iUnion_fintype _ hdisj']\n"),
        ('    simpa using FiniteProbabilitySpace.measureReal_prod ({a} : Set Ω_X) (S_a a)\n',
         '    exact FiniteProbabilitySpace.measureReal_prod ({a} : Set Ω_X) (S_a a)\n'),
        ('            symm\n            simpa [pX] using\n              (FiniteProbabilitySpace.measureReal_preimage_finset\n                (Ξ := CoinTape nX) (Ω := Ω_X) φ_X Finset.univ)\n',
         '            have h := FiniteProbabilitySpace.measureReal_preimage_finset\n                (Ξ := CoinTape nX) (Ω := Ω_X) φ_X Finset.univ\n            rw [Finset.coe_univ] at h\n            exact h.symm\n'),
        ('        rw [FiniteProbabilitySpace.measureReal_preimage_finset\n',
         '        erw [FiniteProbabilitySpace.measureReal_preimage_finset\n'),
        ('        linarith)\n',
         '        exact this)\n')],
    # simp now writes `if ¬P then 1 else 0`, which `split` no longer finds: the card bound,
    # the bound in [0, 1] and the sum are proved with `card_filter`, `ite_nonneg` and
    # `split_ifs`.
    'CommunicationComplexity.PublicCoin.FiniteMessage.Protocol.exists_good_randomness': [
        ('      split <;> simp [Fintype.card_fin]\n',
         '      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)\n'),
        ('          (fun ωs => by simp [Set.mem_Icc]; split <;> norm_num)\n',
         '          (fun ωs => Set.mem_Icc.mpr ⟨ite_nonneg zero_le_one le_rfl, ite_le_one le_rfl zero_le_one⟩)\n'),
        ('          ext ω; simp [g, Set.indicator_apply]\n',
         '          ext ω; simp [g, Set.indicator_apply]; split_ifs <;> simp_all\n'),
        ('      simp [Finset.card_filter]\n',
         '      rw [Finset.card_filter, Nat.cast_sum]\n      refine Finset.sum_congr rfl fun i _ => ?_\n      split_ifs <;> simp\n')],
    # `volume` on `Unit` (`dirac ()`) is no longer a probability measure by instance search;
    # it is given before `FiniteProbabilitySpace.of`. What is defined does not change.
    'CommunicationComplexity.Unit.finiteProbabilitySpace': [
        ('  FiniteProbabilitySpace.of Unit',
         '  haveI : IsProbabilityMeasure (volume : Measure Unit) := Measure.dirac.isProbabilityMeasure\n  FiniteProbabilitySpace.of Unit')],
    # As product_coin_approx: `erw` where `rw` matched.
    'CommunicationComplexity.PublicCoin.FiniteMessage.Protocol.newmanProtocol_ApproxComputes': [
        ('  rw [FiniteProbabilitySpace.measureReal_prod]\n',
         '  erw [FiniteProbabilitySpace.measureReal_prod]\n')],

}


# Mathlib lemmas renamed since TCSlib's version, old -> new (last
# component; a namespace written before it stays). Same statement.
RENAMES = {
    "measureReal_univ_eq_one": "probReal_univ",
    "filter_card_add_filter_neg_card_eq_card": "card_filter_add_card_filter_not",
    "filter_union_filter_neg_eq": "filter_union_filter_not_eq",
    # The primed one (an a.e. bound) is the unprimed one now.
    "bdd_mul'": "bdd_mul",
    # Lean core's: the sortedness of `mergeSort`, as `Pairwise`.
    "sorted_mergeSort": "pairwise_mergeSort",
    # Lean v4.34 (PhysLib's) names `if_pos` and the like after what they rewrite;
    # ours has only the old names, same statements.
    "ite_eq_left": "if_pos",
    "ite_eq_right": "if_neg",
    "dite_eq_left": "dif_pos",
    "dite_eq_right": "dif_neg",
}
# Changes of signature that are the same text change everywhere.
TEXT_FIXES = [
    # `zero_le`'s argument is implicit now (`Nat.zero_le`'s is not).
    (r"(?<![\w.'])zero_le _(?![\w'])", "zero_le"),
    # `DFunLike`'s field lost its prime.
    (r"(?<![\w.'])coe_injective'(?=\s*:=)", "coe_injective"),
]
# Names whose meanings Mathlib exchanged: `add_le_add_left h a` is now
# `b + a ≤ c + a`, which `add_le_add_right` was, and the other way round.
SWAPS = [("add_le_add_left", "add_le_add_right")]


def taken_names(kb_path: Path, repo: str) -> set[str]:
    """Names the knowledge base already gives to something not from `repo`."""
    import sqlite3
    db = sqlite3.connect(f"file:{kb_path}?mode=ro", uri=True)
    return {n for n, r in db.execute(
        "SELECT name, json_extract(meta, '$.lean_from.repo') FROM nodes") if r != repo}


def kb_names(kb_path: Path) -> set[str]:
    import sqlite3
    db = sqlite3.connect(f"file:{kb_path}?mode=ro", uri=True)
    return {n for (n,) in db.execute("SELECT name FROM nodes")}


def move_names(items: list[dict], moves: dict[str, str]) -> None:
    """Put a name the knowledge base already has elsewhere -- with what is
    declared in its namespace -- under the library's root namespace, in every
    item: `StrategicGame` is the knowledge base's own structure, so
    EconCSLib's is `EconCSLib.StrategicGame`, and `StrategicGame.deviate`
    is `EconCSLib.StrategicGame.deviate`. The original name is kept in
    `from`, so the import compares the item with the right declaration and
    records the change."""
    for it in items:
        old_name = it["name"]
        for old, new in moves.items():
            pat = re.compile(rf"(?<![\w.']){re.escape(old)}(?![\w'!?])")
            for f in ("name", "statement", "proof", "body"):
                if f in it:
                    it[f] = pat.sub(new, it[f])
            it["context"] = [pat.sub(new, c) for c in it["context"]]
            it["depends_on"] = [pat.sub(new, d) for d in it["depends_on"]]
            if "mutual" in it:
                it["mutual"] = [pat.sub(new, d) for d in it["mutual"]]
        it["renamed"] = dict(moves)  # for `aftd import`, to find the context in the original
        if it["name"] != old_name:
            it["from"] = {**it.get("from", {}), it["name"]: old_name}
            it["context_notes"].append(
                f"`{old_name}` is `{it['name']}` here: the knowledge base has a `{old_name}` of its own")


_BOUND = [
    re.compile(r"[({\[⦃]\s*([^:()\[\]{}⦃⦄]+?)\s*:"),  # binder groups
    re.compile(r"(?:∑|∏|⋃|⋂|⨆|⨅|∀|∃!?|λ|\bfun)\s*([^,:=∈()]+?)\s*(?:[,:∈]|=>)"),
    re.compile(r"\{\s*([\w']+)\s*(?:\||∈|:)"),  # set-builder
]


_BARE = re.compile(r"(?<![\w.'@])((?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*)")


def untangle_names(items: list[dict], kb_names: set[str]) -> None:
    """The library was compiled file by file; here it shares one environment
    with the knowledge base, so a bare name can mean two things.

    A bare `x` that the graph resolves to `NS.x` (through `open NS`) while a
    root `x` exists too is written `NS.x`. A short bare `x` the statement
    never binds is an auto-bound implicit, and Lean would now bind it to a
    constant `x` it can see instead -- at the root (`[Preorder V]` became
    TCSlib's `V`) or in a namespace the declaration's name or an `open`
    puts in scope (`TimeM T` met `Cslib.Algorithms.Lean.T`, a running time
    from a file `TimeM`'s does not import): it is renamed within the item."""
    names = set(kb_names) | {it["name"] for it in items}
    roots = {n for n in names if "." not in n}
    for it in items:
        fields = [f for f in ("statement", "proof", "body") if f in it]
        text = "\n".join(it[f] for f in fields)
        deps = set(it["depends_on"]) | {it["name"]} | set(it.get("mutual", []))
        bound = {w for rx in _BOUND for m in rx.finditer(it["statement"]) for w in m.group(1).split()}
        used = set(_BARE.findall(text))
        parts = it["name"].split(".")[:-1]
        scope = {".".join(parts[:k]) for k in range(1, len(parts) + 1)}
        for m in re.finditer(r"^open\s+(?:scoped\s+)?((?:[\w.']+[ \t]*)+?)[ \t]+in$", it["statement"], re.M):
            scope |= set(m.group(1).split())
        seen = {x for x in used if len(x) <= 3 and any(f"{p}.{x}" in names for p in scope)}
        for x in sorted(((used & roots) | seen) - deps):
            bare = re.compile(rf"(?<![\w.'@]){re.escape(x)}(?![\w'!?])")
            means = sorted(d for d in deps if d.endswith("." + x))
            if len(means) == 1 and x in roots:
                qual = re.compile(rf"(?<![\w.'@]){re.escape(x)}(?![\w'!?.])")
                for f in fields:
                    it[f] = qual.sub(means[0], it[f])
                it["context_notes"].append(f"`{x}` is written `{means[0]}`: a root `{x}` exists too")
            elif (not means and len(x) <= 3 and x not in bound
                  and re.search(rf"(?<![\w.'@]){re.escape(x)}(?![\w'!?.])", it["statement"])):
                # Only a standalone `x`: in `UF.init` (`Kruskal.UF.init`), `UF` is
                # a namespace, not an implicit.
                fresh = next(y for y in (x + "'" * k for k in range(1, 9))
                             if y not in roots and not any(f"{p}.{y}" in names for p in scope)
                             and not re.search(rf"(?<![\w.']){re.escape(y)}(?![\w'])", text))
                for f in fields:
                    it[f] = bare.sub(fresh, it[f])
                it["context_notes"].append(
                    f"the implicit `{x}` is `{fresh}` here: `{x}` names a declaration of the knowledge base")


def rename_mathlib(it: dict) -> None:
    """Apply `RENAMES` to an item's statement and proof or body."""
    hit = False
    for field_ in ("statement", "proof", "body"):
        if field_ not in it:
            continue
        for old, new in RENAMES.items():
            text, n = re.subn(rf"(?<![\w'])((?:[\w']+\.)*){re.escape(old)}(?![\w'])", rf"\g<1>{new}", it[field_])
            if n:
                it[field_], hit = text, True
        for rx, new in TEXT_FIXES:
            text, n = re.subn(rx, new, it[field_])
            if n:
                it[field_], hit = text, True
        for x, y in SWAPS:
            # Only the root names: `Nat.add_le_add_left` is core's, which kept its meaning.
            pat = rf"(?<![\w'.])({re.escape(x)}|{re.escape(y)})(?![\w'])"
            text, n = re.subn(pat, lambda m: y if m.group(1) == x else x, it[field_])
            if n:
                it[field_], hit = text, True
    if hit:
        it["context_notes"].append("Mathlib names of today")


def adapt(it: dict) -> str:
    """Apply `ADAPT` to an item; a problem, or ''. `old` is looked for in the
    statement and the proof or body together; an empty `old` appends `new`
    to the proof or body (a declaration written here, after it)."""
    field_ = "proof" if "proof" in it else "body"
    texts = {"statement": it["statement"] + "\n", field_: it.get(field_, "") + "\n"}
    for old, new in ADAPT.get(it["name"], []):
        if not old:
            texts[field_] = texts[field_].rstrip("\n") + new + "\n"
            continue
        n = sum(t.count(old) for t in texts.values())
        if n != 1:
            return f"{it['name']}: adaptation expects {old.strip()!r} once, found {n}"
        k = next(k for k, t in texts.items() if old in t)
        texts[k] = texts[k].replace(old, new)
    it["statement"], it[field_] = texts["statement"][:-1], texts[field_][:-1]
    if it["name"] in ADAPT:
        it["context_notes"].append("adapted to our Mathlib")
    return ""


# --------------------------------------------------------------- rewriting
_NONCOMPUTABLE = re.compile(r"ℝ≥0∞|\bENNReal\b|\bPMF\b|\bMeasure\b|\bvolume\b|∫|\bℙ\b")
_DOC = re.compile(r"\A\s*/--(.*?)-/\s*", re.S)
_HEAD = re.compile(
    r"^((?:[ \t]*@\[[^\]]*\][ \t]*\n?)*[ \t]*)"
    r"((?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial|scoped|local)\s+)*)"
    r"(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\b"
    r"((?:\s*\(\s*priority\s*:=[^)]*\))?)"  # `instance (priority := low)`, not a binder
    r"\s*((?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*(?:\.(?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*)*)?",
    re.M,
)
KINDS = {"lemma": "theorem", "theorem": "theorem", "def": "def", "abbrev": "abbrev",
         "instance": "instance", "structure": "structure", "class": "class",
         "inductive": "inductive", "opaque": "def"}


def split_decl(src: str, is_def: bool, inductive: bool = False) -> tuple[str, str]:
    """(header, body): the body starts at the `:=`, `where` or first `|` at
    bracket depth 0 that ends the signature: a constructor of an inductive,
    or a match arm (`| pat => ...`) of an equation-style body. A type may
    itself hold a `let x : T := v` (whose `:=` is its own) or a `match`
    (whose arms are not a body)."""
    depth, i, n = 0, 0, len(src)
    lets, matched = 0, False
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            i = src.find("\n", i)
            i = n if i < 0 else i
            continue
        if src.startswith("/-", i):
            j, d = i + 2, 1
            while j < n and d:
                if src.startswith("/-", j):
                    d, j = d + 1, j + 2
                elif src.startswith("-/", j):
                    d, j = d - 1, j + 2
                else:
                    j += 1
            i = j
            continue
        if c in "([{⦃⟨":
            depth += 1
        elif c in ")]}⦄⟩":
            depth -= 1
        elif depth == 0:
            if src.startswith(":=", i):
                if lets:
                    lets, i = lets - 1, i + 2
                    continue
                return src[:i].rstrip(), src[i:].strip()
            word = re.match(r"(let|have|match)\b", src[i:])
            if word and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_.'")):
                if word.group(1) == "match":
                    matched = True
                else:
                    lets += 1
            if re.match(r"where\b", src[i:]) and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_.'")):
                return src[:i].rstrip(), src[i:].strip()
            line = src[i: (src.find("\n", i) + 1 or n + 1) - 1]
            if (c == "|" and not matched and src[src.rfind("\n", 0, i) + 1: i].strip() == "" and "\n" in src[:i]
                    and (inductive or (re.match(r"\|[^\n]*?=>", line)
                                       and ":=" not in line.split("=>")[0]))):
                # A match arm opening a line: an equation-style body. A
                # type that opens a line with an absolute value
                # (`|f x| = 1 := by`) has no `=>` before its `:=`.
                return src[:i].rstrip(), src[i:].strip()
        i += 1
    return src.rstrip(), ""


def comment_spans(src: str) -> list[tuple[int, int]]:
    """(start, end) of every comment, block comments nested as Lean nests them."""
    out, i, n = [], 0, len(src)
    while i < n:
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            out.append((i, j))
            i = j
        elif src.startswith("/-", i):
            j, depth = i + 2, 1
            while j < n and depth:
                if src.startswith("/-", j):
                    depth, j = depth + 1, j + 2
                elif src.startswith("-/", j):
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            out.append((i, j))
            i = j
        else:
            i += 1
    return out


def rewrite(d: Decl, name: str, short: str, anonymous: bool,
            context: list[str] | None = None) -> tuple[str, str, str, str, list[str]]:
    """(kind, statement, body, doc, notes): the chunk made self-contained,
    with `context` (default: the file's) written out in front."""
    text = d.text
    notes = []
    doc = ""
    spans = comment_spans(text)
    h = next((m for m in _HEAD.finditer(text) if not any(a <= m.start(3) < b for a, b in spans)), None)
    if h is None:
        raise ValueError("no declaration head")
    # The doc comment right before the head (after any `... in` prefixes)
    # goes into the node's doc, where `Node.source` puts it back.
    before = text[: h.start()].rstrip()
    for a, b in spans:
        if b == len(before) and text.startswith("/--", a):
            doc = " ".join(text[a + 3: b - 2].split())
            text = text[:a] + text[h.start():]
            break
    spans = comment_spans(text)
    h = next(m for m in _HEAD.finditer(text) if not any(a <= m.start(3) < b for a, b in spans))
    attrs, mods, kw, prio, declared = h.groups()
    kind = KINDS[kw]
    if re.search(r"\bscoped\s", attrs):
        # A scoped attribute needs a `namespace` block, which a module of its
        # own does not have; the library's files open the namespace anyway.
        attrs = re.sub(r"\bscoped\s+", "", attrs)
        notes.append("scoped attribute global")
    mods_l = mods.split()
    if "private" in mods_l:
        mods_l.remove("private")
        notes.append("private")
    if d.noncomputable and kind in ("def", "abbrev", "instance") and "noncomputable" not in mods_l:
        mods_l.insert(0, "noncomputable")
        notes.append("noncomputable section")
    elif (kind in ("def", "abbrev", "instance") and "noncomputable" not in mods_l
          and _NONCOMPUTABLE.search(_strip_comments(text))):
        # Newer Lean has more of Mathlib's measure theory noncomputable (the
        # `AddCommMonoid` of `ℝ≥0∞`), and refuses to compile a definition
        # TCSlib's Lean compiled. `noncomputable` changes nothing proved, and
        # the comparison sets it aside.
        mods_l.insert(0, "noncomputable")
        notes.append("noncomputable")
    if anonymous or declared is None or declared in (":",):
        head = f"{attrs}{' '.join(mods_l) + ' ' if mods_l else ''}{kw}{prio} {name}"
        notes.append("instance named")
        rest_from = h.end(4)
    else:
        head = f"{attrs}{' '.join(mods_l) + ' ' if mods_l else ''}{kw}{prio} {name}"
        rest_from = h.end(5)
    decl = text[: h.start()] + head + text[rest_from:]
    if declared and declared != name and not anonymous:
        notes.append("namespace in the name")
    ctx = "".join(f"{c} in\n" for c in (d.context if context is None else context))
    is_def = kind != "theorem"
    stmt, body = split_decl(decl, is_def, inductive=kind == "inductive")
    return kind, (ctx + stmt).strip(), body, doc, notes


# ------------------------------------------------- notation and namespaces
# A notation command cannot go in front as `cmd in`: Lean parses `cmd in decl`
# whole before it runs `cmd`, so the declaration cannot use the new token, and
# a `scoped` one needs a namespace. Every node is its own module, so the few
# declarations that use TCSlib's notation get it unfolded (recorded as
# adapted, with the diff), and the notation commands are left out.
_NOTATION = re.compile(
    r"(?:@\[[^\]]*\]\s*)?(?:(?:local|scoped)\s+)?(?:notation|infix|infixl|infixr|prefix|postfix)\b"
)
# The tokens of TCSlib's notations, to catch a use left folded.
_TOKENS = ("⟫_𝔹", "χ_[", "̂(", "≤ₚ")
_CLOSE = {"(": ")", "[": "]", "{": "}", "⟨": "⟩", "⟪": "⟫"}


def _group(s: str, i: int) -> int:
    """The index just past the bracket group opening at s[i]."""
    stack = []
    for j in range(i, len(s)):
        if s[j] in _CLOSE:
            stack.append(_CLOSE[s[j]])
        elif stack and s[j] == stack[-1]:
            stack.pop()
            if not stack:
                return j + 1
    raise ValueError(f"unbalanced {s[i]!r}")


def _split_top(s: str, sep: str = ",") -> list[str]:
    out, depth, start = [], 0, 0
    for j, c in enumerate(s):
        if c in _CLOSE:
            depth += 1
        elif c in _CLOSE.values():
            depth -= 1
        elif c == sep and depth == 0:
            out.append(s[start:j])
            start = j + 1
    return out + [s[start:]]


def _arg(t: str) -> str:
    """`t` as an argument: in parentheses unless it is one atom already."""
    t = t.strip()
    if re.fullmatch(r"[\w.'₀-₉]+", t) or (t[:1] in _CLOSE and _group(t, 0) == len(t)):
        return t
    return f"({t})"


def _unfold_code(s: str) -> str:
    # χ_[S]  ->  (BooleanAnalysis.chiS S)
    while (i := s.find("χ_[")) >= 0:
        j = _group(s, i + 2)
        s = f"{s[:i]}(BooleanAnalysis.chiS {_arg(s[i + 3:j - 1])}){s[j:]}"
    # ⟪f, g⟫_𝔹  ->  (BooleanAnalysis.innerProduct f g)
    while (k := s.find("⟫_𝔹")) >= 0:
        i = s.rfind("⟪", 0, k)
        while _group(s, i) != k + 1:
            i = s.rfind("⟪", 0, i)
        a, b = _split_top(s[i + 1:k])
        s = f"{s[:i]}(BooleanAnalysis.innerProduct {_arg(a)} {_arg(b)}){s[k + 4:]}"
    # f̂(S)  ->  (BooleanAnalysis.fourierCoeff f S), f an identifier
    while (m := re.search(r"([A-Za-z_][\w.'₀-₉]*)\s*̂\(", s)):
        j = _group(s, m.end() - 1)
        s = f"{s[:m.start()]}(BooleanAnalysis.fourierCoeff {m.group(1)} {_arg(s[m.end():j - 1])}){s[j:]}"
    return s


def unfold_notation(text: str) -> str:
    """TCSlib's notation in the code (not the comments) of `text`, unfolded."""
    out, at = [], 0
    for a, b in comment_spans(text):
        out += [_unfold_code(text[at:a]), text[a:b]]
        at = b
    return "".join(out + [_unfold_code(text[at:])])


def folded(text: str) -> list[str]:
    code = _strip_comments(text)
    return [t for t in _TOKENS if t in code]


def namespaces(names) -> set[str]:
    out = set()
    for n in names:
        parts = n.split(".")
        out.update(".".join(parts[:k]) for k in range(1, len(parts)))
    return out


def qualify(x: str, parts: list[str], tcs_ns: set[str]) -> str:
    """The namespace `open x` meant inside namespace `parts`: the innermost
    `parts[:k].x` that exists, else `x` itself."""
    if x.startswith("_root_."):
        return x
    return next((f"{'.'.join(parts[:k])}.{x}" for k in range(len(parts), 0, -1)
                 if f"{'.'.join(parts[:k])}.{x}" in tcs_ns), x)


def qualify_opens(stmt: str, namespace: list[str], tcs_ns: set[str]) -> str:
    """The same for the declaration's own `open ... in` prefixes, which are
    part of its text (so the import records it as adapted, with the diff)."""
    parts = ".".join(namespace).split(".") if namespace else []

    def one(m):
        return (f"open {m.group(1) or ''}"
                + " ".join(qualify(x, parts, tcs_ns) for x in m.group(2).split()) + " in")

    return re.sub(r"^open\s+(scoped\s+)?((?:[\w.']+[ \t]*)+?)[ \t]+in$", one, stmt, flags=re.M)


def fit_context(context: list[str], have: set[str], tcs_only: set[str],
                namespace: list[str] = (), tcs_ns: set[str] = frozenset()) -> list[str]:
    """The context a declaration can be elaborated in on its own: without
    notation commands, and with `open` leaving out TCSlib namespaces that
    nothing it imports declares (Lean refuses to open an unknown namespace).
    An `open` written inside `namespace A.B` resolves against `A.B.X`, then
    `A.X`, then `X`, the innermost that exists; out of the namespace, the
    one it meant is written in full."""
    parts = ".".join(namespace).split(".") if namespace else []
    out = []
    for c in context:
        if _NOTATION.match(c):
            continue
        # One name, then names each after whitespace: `(?:[\w.']+\s*)+` matched
        # the same lines, but tried every split of a long name before failing on
        # one like `open Complex (I normSq)`, which took minutes.
        m = re.fullmatch(r"open\s+(scoped\s+)?([\w.']+(?:\s+[\w.']+)*)", c.strip())
        if m:
            names = [qualify(x, parts, tcs_ns) for x in m.group(2).split()]
            keep = [x for x in names if x not in tcs_only or x in have]
            if not keep:
                continue
            c = f"open {m.group(1) or ''}{' '.join(keep)}"
        out.append(c)
    return out


# ------------------------------------------------- notation from elsewhere
# Notation, macros and syntax are commands, not declarations: no node carries
# them, and a module that uses `⟪tm⟫` or `✓[c]` defined in another file of the
# library does not parse. With an exact graph (EconCSLib, CSLib) each item
# carries, in front of it, the commands that were in force where it stands
# and whose tokens it uses. TCSlib's few notations are unfolded instead.
# `scoped[NS] infixl ...` is scoped to NS wherever it is written (QuantumInfo's
# `⊗ₖ` for HermitianMat.kronecker, written outside its namespace).
_META = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*meta\s", re.M)
_SYNTAX_CMD = re.compile(
    r"(?:@\[[^\]]*\]\s*)?(?:(scoped|local)(?:\[([\w.']+)\])?\s+)?"
    r"(notation\d?|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|declare_syntax_cat|elab|elab_rules)\b")
_COMMON = set("()[]{},.:;|!?&⟨⟩¬⊕+-*/=<>≤≥^%$#@~") | {":=", "=>", "->", "→", "↦", "fun", "by", "do"}


@dataclass
class SyntaxGroup:
    """Consecutive notation/macro/syntax commands of a file, which work together."""
    path: str
    line: int
    namespace: str
    texts: list[str]
    local: bool  # `local`: nowhere but its own file
    scoped: bool  # `scoped`: where its namespace is open
    tokens: set[str]


def syntax_groups(root: Path, paths: list[str]) -> dict[str, list[SyntaxGroup]]:
    out: dict[str, list[SyntaxGroup]] = {}
    for path in paths:
        f = root / path
        if not f.is_file():
            continue
        groups: list[SyntaxGroup] = []
        scopes: list[tuple[str, str]] = []
        last_end = -1
        for line, chunk in _chunks(f.read_text()):
            code = _strip_comments(chunk).strip()
            m = _SCOPE.match(code)
            if m:
                scopes.append((m.group(1), m.group(2)))
                continue
            if re.match(r"mutual\b", code):
                scopes.append(("mutual", ""))
                continue
            if re.match(r"end\b", code):
                if scopes:
                    scopes.pop()
                continue
            c = _SYNTAX_CMD.match(code)
            if not c:
                last_end = -1
                continue
            ns = c.group(2) or ".".join(n for k, n in scopes if k == "namespace" and n)
            toks = {t.strip() for t in re.findall(r'"([^"\n]+)"', code)}
            toks = {t for t in toks if t and t not in _COMMON}
            if groups and last_end == len(groups) and groups[-1].namespace == ns:
                g = groups[-1]
                g.texts.append(code)
                g.tokens |= toks
                g.local |= c.group(1) == "local"
                g.scoped |= c.group(1) == "scoped"
            else:
                groups.append(SyntaxGroup(path, line, ns, [code], c.group(1) == "local",
                                          c.group(1) == "scoped", toks))
            last_end = len(groups)
        out[path] = groups
    return out


def carried_syntax(name: str, d: Decl, path: str, g: Graph,
                   groups: dict[str, list[SyntaxGroup]], code: str) -> list[str]:
    """The notation commands to put in front of `name`: in force where it
    stands in the library -- its own file above it, or a file its module
    imports (not `local` there), `scoped` ones only where their namespace is
    entered or opened -- and with a token the declaration uses.

    They go in as commands of their own, before the declaration (a notation
    chained with `in` is not in force while that one command is parsed), each
    `local`: every module that needs one has its own copy, and a global one
    would be declared twice wherever two of them are imported. Their
    namespace is opened first, so the names on their right resolve as they
    did."""
    module = g.decl[name][0]
    seen = {module.replace(".", "/") + ".lean": True}
    for m in g.reach(module):
        seen[m.replace(".", "/") + ".lean"] = False
    ns_here = ".".join(d.namespace)
    opened = set()
    for c in d.context:
        m = re.fullmatch(r"open\s+(?:scoped\s+)?([\w.']+(?:\s+[\w.']+)*)", c.strip())
        if m:
            opened |= set(m.group(1).split())
    out = []
    for p, own in seen.items():
        for grp in groups.get(p, []):
            if own and grp.line >= d.line:
                continue
            if grp.local and not own:
                continue
            if grp.scoped and not (ns_here == grp.namespace or ns_here.startswith(grp.namespace + ".")
                                   or any(grp.namespace == o or grp.namespace.endswith("." + o)
                                          for o in opened)):
                continue
            if not grp.tokens or not any(t in code for t in grp.tokens):
                continue
            if grp.namespace:
                # As inside `namespace A.B`, where `A.x` resolves too.
                parts = grp.namespace.split(".")
                out.append("open " + " ".join(".".join(parts[:k]) for k in range(1, len(parts) + 1)))
            out += [_localize(t) for t in grp.texts]
    # The precheck resolves a notation's right side where it is declared,
    # which here is ahead of the variables (`(IST i).le`) and of names the
    # library had declared by then. It only checks, so it is off.
    if out:
        out.insert(0, "set_option quotPrecheck false")
        # A notation naming a variable of the file (`(IST i).le` after
        # `variable [IST : …]`) means that variable where it is used, as it
        # did there; hygiene would rename it `IST✝` and lose it.
        names = {w for c in d.context if c.startswith("variable")
                 for rx in _BOUND for m in rx.finditer(c) for w in m.group(1).split()}
        if any(re.search(rf"(?<![\w.']){re.escape(w)}(?![\w'])", t) for w in names for t in out[1:]):
            out.insert(1, "set_option hygiene false")
            out.append("set_option hygiene true")
    return out


def _localize(text: str) -> str:
    """`scoped notation …` or `macro …` as `local notation …`, `local macro …`.
    A syntax category has no local form, and stays as it is."""
    m = _SYNTAX_CMD.match(text)
    if not m or m.group(3) == "declare_syntax_cat":
        return text
    head = text[: m.start(3)]
    if m.group(1):
        head = head[: m.start(1)]
    return f"{head}local {text[m.start(3):]}"


_IDENT = re.compile(r"(?<![\w.'])@?((?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*(?:\.(?:(?![λΠΣ])[^\W\d])[\w'!?₀-₉ₐ-ₜ]*)*)")


def refs(it: dict, universe: set[str], g: Graph) -> list[str]:
    """The declarations of `universe` that `it`'s source names, resolved as
    Lean resolves them -- the namespaces it stands in, innermost first, then
    the root, then what its context opens; the first that has the name --
    and that Lean could allow it to use."""
    parts = it["name"].split(".")[:-1]
    spaces = [".".join(parts[:k]) for k in range(len(parts), 0, -1)] + [""]
    for c in it["context"]:
        m = re.fullmatch(r"open\s+(?:scoped\s+)?([\w.']+(?:\s+[\w.']+)*)", c.strip())
        if m:
            spaces += m.group(1).split()
    code = _strip_comments(it["statement"] + "\n" + (it.get("proof") or it.get("body") or ""))
    out = []
    for t in sorted(set(_IDENT.findall(code))):
        n = next((f"{sp}.{t}" if sp else t for sp in spaces if (f"{sp}.{t}" if sp else t) in universe), None)
        if n and n != it["name"] and n not in out and g.possible(it["name"], n):
            out.append(n)
    return out


def _tails(names: list[str]) -> set[str]:
    """Each name and each part after one of its dots: `t` is in here exactly
    when some `u` has `u == t or u.endswith("." + t)`."""
    out: set[str] = set()
    for u in names:
        out.add(u)
        i = u.find(".")
        while i != -1:
            out.add(u[i + 1:])
            i = u.find(".", i + 1)
    return out


def simp_lemmas(it: dict, used: list[str], g: Graph) -> list[str]:
    """The `@[simp]` lemmas `simp` could use in `it`: visible to it (`possible`)
    and about a function it uses -- not merely a type it mentions, which
    would bring in every lemma about `Protocol`."""
    used = list(used) + [d for u in used for d in g.unfolds.get(u, ())]
    # With an exact graph (read off the terms), the lemmas missing from it are
    # the ones `simp` used by `rfl`, leaving no trace: those about a type or
    # function the item uses, by their namespace (`TimeM.ret_bind` for a proof
    # about `TimeM`).
    spaces = set(used) if g.exact else set()
    used = [u for u in used if u not in g.types]
    by_token, order, by_space = g.index("simp")
    found = {x for t in _tails(used) for x in by_token.get(t, ())}
    found |= {x for sp in spaces for x in by_space.get(sp, ())}
    return [lemma for lemma in sorted(found, key=order.__getitem__)
            if lemma != it["name"] and lemma in g.decl and g.possible(it["name"], lemma)]


def instances(it: dict, used: list[str], g: Graph) -> list[str]:
    """The TCSlib instances `it` could be using: visible to it, and about a
    constant -- a type included -- that it uses, or that a definition it
    uses is made of (`finiteLowerValue` is a sup over `MixedStrategy n`)."""
    used = list(used) + [d for u in used for d in g.unfolds.get(u, ())]
    by_token, order, _ = g.index("instances")
    found = {x for t in _tails(used) for x in by_token.get(t, ())}
    if g.orphans:
        code = set(_IDENT.findall(_strip_comments(
            it["statement"] + "\n" + (it.get("proof") or it.get("body") or ""))))
        found |= {n for n, need in g.orphans.items() if need <= code}
    return [inst for inst in sorted(found, key=order.__getitem__)
            if inst != it["name"] and inst in g.decl and g.possible(it["name"], inst)]


def text_deps(items: list[dict], g: Graph) -> list[dict]:
    """Dependencies the graph missed. It is read off `.ilean` usage ranges,
    which leave out some references (KKL_balanced uses lowDegree_approx in a
    tactic block; the graph does not say so). A name in the source that
    Lean would resolve to another item -- as written, or under a namespace
    the declaration stands in or opens -- is a dependency, when Lean could
    allow it (an earlier declaration of the file, or an imported module's).
    Returns the items again, dependencies first."""
    names = {it["name"] for it in items}
    for it in items:
        used = refs(it, set(g.decl), g) + it["depends_on"]
        implicit = simp_lemmas(it, used, g) + instances(it, used, g)
        for n in refs(it, names, g) + [x for x in implicit if x in names]:
            if n not in it["depends_on"]:
                it["depends_on"].append(n)
    done, out, by_name = set(), [], {it["name"]: it for it in items}

    def visit(it):
        if it["name"] in done:
            return
        done.add(it["name"])
        for d in it["depends_on"]:
            visit(by_name[d])
        out.append(it)

    for it in items:
        visit(it)
    return out


def drop_unproved(items: list[dict]) -> tuple[list[dict], list[str]]:
    """Without what has a `sorry` in TCSlib, and what depends on it: the
    knowledge base takes only what Lean verified, so they could never go in,
    and checking them costs a REPL round each. Returns (kept, left out)."""
    gone: set[str] = set()
    for it in items:  # dependencies first
        code = _strip_comments(it["statement"] + "\n" + (it.get("proof") or it.get("body") or ""))
        if re.search(r"(?<![\w.])sorry\b", code) or any(d in gone for d in it["depends_on"]):
            gone.add(it["name"])
    return [it for it in items if it["name"] not in gone], [it["name"] for it in items if it["name"] in gone]


def attach_attributes(items: list[dict], attrs: dict[str, list[GlobalAttr]], g: Graph) -> list[str]:
    """Put each global `attribute` command after the declaration whose name it
    marks (a projection or field belongs to its structure), in that module,
    with the name written in full: what imports the module gets it, as what
    imports the file does in TCSlib. Returns the problems."""
    by_name = {it["name"]: it for it in items}
    problems = []
    for path, cmds in attrs.items():
        for a in cmds:
            groups: dict[str, list[str]] = {}
            for raw in a.names:
                bare = raw[len("_root_."):] if raw.startswith("_root_.") else raw
                cands = ([bare] if raw.startswith("_root_.") else
                         [".".join(a.namespace[:k] + [bare]) for k in range(len(a.namespace), -1, -1)])
                owner = next(((c, g.owner(c)) for c in cands if g.owner(c) in by_name), None)
                if owner is None:
                    if any(g.owner(c) for c in cands):
                        continue  # marks something outside the closure: nothing here uses it
                    problems.append(f"{path}:{a.line}: `attribute [{a.attrs}] {raw}` marks nothing in {LIB.name}")
                    continue
                groups.setdefault(owner[1], []).append(owner[0])
            for owner, names in groups.items():
                it = by_name[owner]
                field_ = "proof" if it["kind"] == "theorem" else "body"
                it[field_] = f"{it[field_].rstrip()}\n\nattribute [{a.attrs}] {' '.join(names)}"
                note = f"global attribute after it ({path}:{a.line})"
                if note not in it["context_notes"]:
                    it["context_notes"].append(note)
    return problems


# ------------------------------------------------------------------- the spec
def informal_index(root: Path) -> tuple[dict, dict]:
    """TCSlib's own dataset of informal statements: (theorems, definitions),
    name -> (title, statement). Other libraries have none; their docstrings
    are used."""
    if not (root / "dataset/tcslib_theorems.jsonl.gz").is_file():
        return {}, {}
    rows = [json.loads(l) for l in gzip.open(root / "dataset/tcslib_theorems.jsonl.gz", "rt")]
    thms, defs = {}, {}
    for r in rows:
        thms[r["lean_name"]] = (r.get("title") or "", r.get("statement_informal") or "")
        raw = r.get("definitions") or []
        if isinstance(raw, str):
            try:
                import ast
                raw = ast.literal_eval(raw)
            except (ValueError, SyntaxError):
                raw = []
        for x in raw:
            if isinstance(x, dict) and x.get("id"):
                defs.setdefault(x["id"], (x.get("title") or "", x.get("informal") or ""))
    return thms, defs


def git_authors(root: Path, commit: str, path: str, text: str) -> str:
    """'' when the file names its authors (`aftd import` reads that line);
    otherwise who committed to it up to `commit`, first author first, by
    name only, said to come from the git history."""
    if re.search(r"^\s*Authors?\s*:", text[:3000], re.M):
        return ""
    r = subprocess.run(["git", "-C", str(root), "log", "--reverse", "--no-merges",
                        "--format=%an", commit, "--", path], capture_output=True, text=True)
    names = list(dict.fromkeys(n.strip() for n in r.stdout.splitlines() if n.strip()))
    return f"{', '.join(names)} (from the file's git history)" if names else ""


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("clone", help="a clone of the library, read as data")
    ap.add_argument("names", nargs="?", help="file with the results to bring in, one Lean name per line")
    ap.add_argument("-o", "--out", required=True)
    ap.add_argument("--lib", choices=sorted(LIBS), default="tcslib")
    ap.add_argument("--graph", help="its dep_graph.json; default: CLONE/dep_graph.json")
    ap.add_argument("--all", action="store_true",
                    help="every declaration of the library, but the modules it leaves out")
    ap.add_argument("--kb", help="the knowledge base: a name it already has elsewhere moves "
                                  "under the library's root namespace")
    ap.add_argument("--commit", help="default: the clone's HEAD")
    args = ap.parse_args()
    global LIB
    LIB = LIBS[args.lib]
    root = Path(args.clone)
    commit = args.commit or subprocess.run(["git", "-C", str(root), "rev-parse", "HEAD"],
                                           capture_output=True, text=True, check=True).stdout.strip()
    g = Graph(root, Path(args.graph) if args.graph else None)
    lake = next((root / f for f in ("lakefile.lean", "lakefile.toml") if (root / f).exists()), None)
    options = project_options(lake.read_text() if lake else "")
    if args.all:
        wanted = [n for n, (m, _, _) in g.decl.items()
                  if not any(m == x or m.startswith(x + ".") for x in LIB.exclude)]
    elif args.names:
        wanted = [l.split("#")[0].strip() for l in Path(args.names).read_text().splitlines()]
        wanted = [w for w in wanted if w]
    else:
        ap.error("give NAMES or --all")
    unknown = [w for w in wanted if w not in g.decl]
    if unknown:
        print("not in dep_graph.json:", ", ".join(unknown), file=sys.stderr)
        return 1
    # Namespaces only the library declares: opening one needs a declaration in it
    # among what the node imports. Ones Mathlib has too are always there.
    theirs = {d["name"] for _, _, x in g.decl.values() for d in x["deps"]
              if not ours(d["module"])}
    tcs_ns = namespaces(g.decl)
    tcs_only = tcs_ns - namespaces(theirs)
    thms, defs = informal_index(root)
    files: dict[str, list[Decl]] = {}
    attrs: dict[str, list[GlobalAttr]] = {}
    authors: dict[str, str] = {}
    problems: list[str] = []
    made: dict[str, dict | None] = {}
    notations = syntax_groups(root, sorted({g.path(n) for n in g.decl})) if g.exact else {}
    groups: dict[str, tuple[str, int]] = {}

    def make(name: str) -> dict | None:
        module, raw, info = g.decl[name]
        path = g.path(name)
        if path not in files:
            attrs[path] = []
            files[path] = read_file((root / path).read_text(), attrs[path])
        line = info["startLine"] + 1  # .ilean lines count from 0
        at = [d for d in files[path] if d.line <= line <= d.end]
        if len(at) != 1:
            problems.append(f"{name}: {len(at)} chunks at {path}:{line}")
            return None
        d = at[0]
        groups[name] = (path, d.mutual)
        short = name.rsplit(".", 1)[-1]
        h = _HEAD.search(_DOC.sub("", d.text, count=1))
        anonymous = bool(h) and h.group(3) == "instance" and not h.group(5)
        context = fit_context(d.context, namespaces(g.closure([name]) - {name}), tcs_only,
                              d.namespace, tcs_ns)
        # Inside `namespace A.B` a name resolves against `A.B.x`, then `A.x`.
        # A declaration named `A.B.f` gets that back for itself, but not for
        # the `variable` lines in front of it, and `List.f` written inside
        # `namespace A` gets `List`, not `A`: those open what they stood in.
        # A declaration named `Matrix.f` gets `Matrix`'s names back, but not its
        # scoped notation (`ᴴ`, `⊗ₖ`): a namespace Mathlib has too, which is
        # always there to open, is opened.
        ns = ".".join(d.namespace)
        if ns:
            parts = ns.split(".")
            prefixes = [".".join(parts[:k]) for k in range(1, len(parts) + 1)]
            if any(c.startswith("variable") for c in context) or not name.startswith(ns + "."):
                have = namespaces(g.closure([name]) - {name})
                opened = [x for x in prefixes if x in have or (x in tcs_ns and x not in tcs_only)]
            else:
                opened = [x for x in prefixes if x in tcs_ns and x not in tcs_only]
            if opened:
                context = [f"open {' '.join(opened)}"] + context
        # What the file leaves to the project, the project's value: Lean's
        # default, which our lakefile turns off (an unknown identifier in a
        # signature is an implicit variable in TCSlib, an error here).
        # `variable {𝕜} [RCLike 𝕜]`: PhysLib's Lean (v4.34) makes the bare binder a
        # `Type`; ours looks for the instances first and runs out (`StarAddMonoid 𝕜`).
        # The type is written out; `aftd import` accepts that as the original line.
        context = [re.sub(r"^(variable\b.*?)\{([^\s:{}]+)\}(\s*\[RCLike \2\])", r"\1{\2 : Type*}\3", c)
                   for c in context]
        set_here = {m.group(1) for c in context if (m := re.match(r"set_option\s+(\w+)", c))}
        context = [f"set_option {o} {v}" for o, v in options.items() if o not in set_here] + context
        carried = (carried_syntax(name, d, path, g, notations, _strip_comments(d.text))
                   if g.exact else [])
        try:
            kind, stmt, body, doc, notes = rewrite(d, name, short, anonymous, context)
            stmt, body = unfold_notation(stmt), unfold_notation(body)
            stmt = qualify_opens(stmt, d.namespace, tcs_ns)
            # `attribute [scoped grind] x in` needs a `namespace` block; with
            # `in` it is meant for this declaration only, which is `local`.
            while (new := re.sub(r"^(attribute\s*\[[^\]\n]*?)\bscoped\s+", r"\1local ", stmt,
                                 flags=re.M)) != stmt:
                stmt = new
        except (ValueError, KeyError) as e:
            problems.append(f"{name}: {e}")
            return None
        left = folded(stmt + "\n" + body)
        if left:
            problems.append(f"{name}: notation left folded: {' '.join(left)}")
        if path not in authors:
            authors[path] = git_authors(root, commit, path, (root / path).read_text())
        title, words = thms.get(name, ("", ""))
        if not words and name in defs:
            title, words = defs[name]
        result = name in wanted
        item = {
            "name": name, "kind": kind, "topic": topic_of(module),
            "statement": stmt, "doc": doc,
            "informal": (words or title or doc or name).strip(),
            "depends_on": g.direct(name),
            "repo": LIB.repo, "commit": commit, "path": path,
            **({"authors": authors[path]} if authors[path] else {}),
            "from": {name: f"@{path}:{line}"} if anonymous else {},
            "provenance": "literature" if (result or kind != "theorem") else "lemma",
            "source": (f"{title}, as formalized in {LIB.name} (`{name}`)" if result and title
                       else f"{LIB.name}, `{name}`"),
            "context": context,
            # Notation of the library in force there, as commands before it.
            **({"helpers": "\n".join(carried)} if carried else {}),
            "context_notes": notes,
        }
        if kind == "theorem":
            item["proof"] = body
        else:
            item["body"] = body
        return item

    # The closure, and what the source names that the graph left out of it
    # (`ThreeSATToClique.Assignment`, used in a type), until nothing is new.
    closure = g.closure(wanted)
    while True:
        for n in closure:
            if n not in made:
                made[n] = make(n)
        items = [made[n] for n in g.topo(closure) if made[n]]
        extra = set()
        for it in items:
            used = refs(it, set(g.decl), g)
            extra |= (set(used) | set(simp_lemmas(it, used + it["depends_on"], g))
                      | set(instances(it, used + it["depends_on"], g)))
        extra -= closure
        if not extra:
            break
        closure |= g.closure(extra)
    have = {it["name"] for it in items}
    for it in items:
        it["depends_on"] = [x for x in it["depends_on"] if x in have]
    items = merge_mutual(items, groups)
    for it in items:
        rename_mathlib(it)
    # An adaptation is checked on the text `lake env lean` compiled. Where that
    # had names moved or written in full (below), it is applied after them.
    later = [it for it in items if adapt(it)]
    items = text_deps(items, g)
    items, unproved = drop_unproved(items)
    for n in unproved:
        print(f"left out, `sorry` in {LIB.name}: {n}" + (" (a result asked for)" if n in wanted else ""),
              file=sys.stderr)
    problems += attach_attributes(items, attrs, g)
    asked = sum(1 for i in items if i["name"] in wanted)
    # Last: everything before reads the graph, by the library's names.
    if args.kb:
        taken = taken_names(Path(args.kb), LIB.repo)
        clash = sorted({it["name"] for it in items} & taken)
        if clash:
            print(f"moved under {LIB.root}: {', '.join(clash)}", file=sys.stderr)
            move_names(items, {n: f"{LIB.root}.{n}" for n in clash})
        untangle_names(items, kb_names(Path(args.kb)))
    problems += [p for p in map(adapt, later) if p]
    Path(args.out).write_text(json.dumps(items, ensure_ascii=False, indent=1))
    print(f"{len(items)} items ({asked} results asked for) "
          f"from {len({i['path'] for i in items})} files -> {args.out}")
    for p in problems:
        print("PROBLEM", p, file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
