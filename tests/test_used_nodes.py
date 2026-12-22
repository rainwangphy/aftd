"""Dependency edges: what Lean says a declaration uses, the text as fallback.

`o.neg` uses the node `CatchUpOutcome.neg` without spelling its name; a missed
edge means a missing import, and the module then fails `lake build` although
the REPL accepted it. Run with `python3 tests/test_used_nodes.py` (no Lean).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.kb import Store
from aftd.kb.knowledge_base import Queued

FAILS = 0


def check(label: str, cond: bool) -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label)
    if not cond:
        FAILS += 1


def main() -> int:
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    kb = KnowledgeBase(Config(), store, types.SimpleNamespace())

    def add(name: str, status: str = "proved"):
        return store.add_node(
            name=name, kind="def", topic="t", statement=f"def {name} : Nat", status=status
        )

    add("CatchUpOutcome")
    add("CatchUpOutcome.neg")
    add("CatchUpOutcome.best")
    add("plain_lemma")

    def deps_of(name: str, source: str) -> set[str]:
        node = add(name, status="stated")
        kb._record_used_nodes(node, source)
        return {d.name for d in store.direct_deps(node.id)}

    got = deps_of("t1", "theorem t1 (o : CatchUpOutcome) : o.neg = o.neg := rfl")
    check("dot notation `o.neg` records CatchUpOutcome.neg", "CatchUpOutcome.neg" in got)
    check("the type name is recorded too", "CatchUpOutcome" in got)
    check("an unused dotted node is not recorded", "CatchUpOutcome.best" not in got)

    got = deps_of("t2", "theorem t2 : True := by unfold CatchUpOutcome.best; exact plain_lemma")
    check("a fully spelled dotted name is recorded", "CatchUpOutcome.best" in got)
    check("an undotted name is still recorded", "plain_lemma" in got)

    got = deps_of("t3", "theorem t3 : x.negative = 1 := rfl")
    check("`.negative` does not match `.neg`", "CatchUpOutcome.neg" not in got)

    got = deps_of("t4", "theorem t4 (l : CnfLit) : l.neg.neg = l := rfl")
    check("`.neg` on another type does not record CatchUpOutcome.neg",
          "CatchUpOutcome.neg" not in got)

    # With Lean answering, the edges are what the elaborated declaration uses.
    store2 = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    answers: dict[str, set[str]] = {}
    asked: list[tuple[str, list[str]]] = []

    def used_constants(source, names, timeout=None):
        asked.append((source, list(names)))
        return {n: answers.get(n, set()) for n in names} if answers is not None else None

    kb2 = KnowledgeBase(Config(), store2, types.SimpleNamespace(used_constants=used_constants))

    def add2(name: str, kind: str = "def", status: str = "proved"):
        return store2.add_node(name=name, kind=kind, topic="t",
                               statement=f"{kind} {name} : Nat", status=status)

    add2("F")  # a library's root-level `F`, `g`, `support`
    add2("g")
    add2("support")
    add2("StrategicGame", kind="structure")
    add2("EconCSLib.StrategicGame", kind="structure")
    add2("Pt", kind="structure")
    add2("norm_rfl", kind="theorem")
    add2("helper_lemma", kind="theorem")
    add2("weight")

    def deps2(name: str, source: str, uses: set[str]) -> set[str]:
        node = add2(name, kind="theorem", status="stated")
        answers.clear()
        answers[name] = uses
        kb2._record_used_nodes(node, source)
        return {d.name for d in store2.direct_deps(node.id)}

    got = deps2("u1", "theorem u1 (F : Finset Nat) (g : Nat → Nat) (p : PMF Nat) : "
                "F.card = F.card ∧ p.support = p.support := by simp [norm_rfl]",
                {"Finset.card", "PMF.support", "Eq", "And"})
    check("a bound variable `F` is not an edge", "F" not in got)
    check("a bound variable `g` is not an edge", "g" not in got)
    check("`p.support` is not an edge to a root-level `support`", "support" not in got)
    check("a theorem the text names stays (rfl simp lemmas leave no trace)",
          "norm_rfl" in got)

    got = deps2("u2", "theorem u2 (G : StrategicGame) : True := trivial",
                {"EconCSLib.StrategicGame", "True", "True.intro"})
    check("Lean's resolution of `StrategicGame` wins over the text",
          got == {"EconCSLib.StrategicGame"})

    got = deps2("u3", "theorem u3 : (default : Pt).x = 0 := rfl",
                {"Pt.x", "Pt.mk", "instInhabitedPt"})
    check("a structure's field and constructor are uses of the structure", "Pt" in got)

    add2("instInhabitedPt", kind="instance")
    got = deps2("u4", "theorem u4 : (default : Pt).x = 0 := rfl",
                {"Pt.x", "instInhabitedPt", "Inhabited.default"})
    check("an instance found by resolution is an edge, unnamed in the text",
          "instInhabitedPt" in got)

    got = deps2("u5", "theorem u5 : weight 0 = 0 := helper_lemma.trans weight.proof_1",
                {"helper_lemma", "weight.proof_1"})
    check("a generated `proof_1` is a use of its declaration", "weight" in got)
    check("and the named lemma is there", "helper_lemma" in got)

    add2("earlier_lemma", kind="theorem")
    got = deps2("u5b", "theorem u5b (n : Nat) : n ∈ Finset.Icc 1 n ∨ n = 0 := by simp only [Finset.mem_Icc]; omega",
                {"earlier_lemma._simp_1", "earlier_lemma.proof_2", "earlier_lemma.match_1",
                 "Finset.mem_Icc"})
    check("what Lean reused from an earlier declaration in the session is no use of it",
          "earlier_lemma" not in got)

    add2("instCoeWeight", kind="instance")
    got = deps2("u7", "theorem u7 : ((3 : Nat) : Int) = 3 := by simp [instCoeWeight]",
                {"Int.ofNat", "Eq"})
    check("an instance the text names stays though the term lost it (a coercion)",
          "instCoeWeight" in got)

    store2.add_node(name="five_coloring", kind="theorem", topic="t",
                    statement="theorem five_coloring : True", status="proved",
                    meta={"helpers": "instance five_coloring_decLineGraphAdj : "
                                     "DecidableRel G.lineGraph.Adj := by infer_instance"})
    got = deps2("u9", "theorem u9 : (Finset.univ.filter (G.lineGraph.Adj e)).card ≤ 4 := sorry",
                {"Finset.filter", "five_coloring_decLineGraphAdj"})
    check("an instance declared in another node's helpers is an edge to that node",
          "five_coloring" in got)

    add2("TotalPreorder", kind="class")
    node = store2.add_node(name="GameTree.Strategy", kind="def", topic="t",
                           statement="variable {N U : Type*} [TotalPreorder U] in\n"
                                     "def GameTree.Strategy (N U : Type*) : Type _",
                           status="stated")
    answers.clear()
    answers["GameTree.Strategy"] = {"List"}
    kb2._record_used_nodes(node, node.source())
    got = {d.name for d in store2.direct_deps(node.id)}
    check("a class in an unused `variable ... in` in front stays an edge",
          "TotalPreorder" in got)

    add2("DefaultCongruence", kind="structure")
    got = deps2("u8", "theorem u8 : True := by unfold DefaultCongruence.r; trivial", {"True"})
    check("a dotted name written out whole stays (unfold leaves no trace)",
          "DefaultCongruence" in got)
    add2("GS.Preferences")
    node = store2.add_node(name="GS.init_inj", kind="theorem", topic="t",
                           statement="open GS in\nvariable (w : Preferences 3) in\n"
                                     "theorem GS.init_inj : True", status="stated")
    answers.clear()
    answers["GS.init_inj"] = {"True"}
    kb2._record_used_nodes(node, node.source())
    got = {d.name for d in store2.direct_deps(node.id)}
    check("after `open GS in`, `Preferences` in front is GS.Preferences", "GS.Preferences" in got)

    node = store2.add_node(name="EconCSLib.dev", kind="theorem", topic="t",
                           statement="open EconCSLib in\nvariable {F : Type*} [Field F] "
                                     "(G : StrategicGame F) in\ntheorem EconCSLib.dev : True",
                           status="stated")
    answers.clear()
    answers["EconCSLib.dev"] = {"True"}
    kb2._record_used_nodes(node, node.source())
    got = {d.name for d in store2.direct_deps(node.id)}
    check("a variable `F` bound in front is no edge to a root-level `F`", "F" not in got)
    check("after `open EconCSLib in`, `StrategicGame` is EconCSLib's",
          "EconCSLib.StrategicGame" in got and "StrategicGame" not in got)

    node = store2.add_node(name="IsBestResponse", kind="def", topic="t",
                           statement="variable {N U : Type*} in\nopen EconCSLib.StrategicGame in\n"
                                     "def IsBestResponse (G : EconCSLib.StrategicGame N U) : Prop",
                           status="stated")
    answers.clear()
    answers["IsBestResponse"] = {"EconCSLib.StrategicGame"}
    kb2._record_used_nodes(node, node.source())
    got = {d.name for d in store2.direct_deps(node.id)}
    check("`EconCSLib.StrategicGame` written out is not also the root `StrategicGame`",
          got == {"EconCSLib.StrategicGame"})

    check("Lean is asked about the names the source declares",
          asked and asked[-1][1] == ["IsBestResponse"])

    # A definition added in the same batch is not proved until the batch is
    # built, but the batch builds it first: what uses it must import it.
    queued_def = add2("batch_def", status="stated")
    queued_def.meta["helpers"] = "lemma batch_support : True := trivial"
    kb2._queued = [Queued(queued_def, lambda: None, lambda why: None)]
    got = deps2("bq1", "theorem bq1 : batch_def = batch_def := rfl", {"batch_def"})
    check("a definition queued in the same batch is an edge", "batch_def" in got)
    got = deps2("bq_helper", "theorem bq_helper : True := batch_support", {"batch_support"})
    check("a queued helper imports its owner's module", got == {"batch_def"})
    kb2._queued = None
    check("a withdrawn helper has no owner", kb2._helper_owner("batch_support") is None)
    got = deps2("bq2", "theorem bq2 : batch_def = batch_def := rfl", {"batch_def"})
    check("an unproved definition outside the batch is not", "batch_def" not in got)

    # A queued node the agents' prover proves meanwhile is replayed once.
    kb2._queued = [Queued(queued_def, lambda: None, lambda why: None)]
    store2.update(queued_def.id, status="proved")
    ids = [i for i, _ in kb2.committed_log()]
    check("a queued node proved meanwhile is replayed once", ids.count(queued_def.id) == 1)
    kb2._queued = None

    # A helper's bound names are no nodes; its notation still names some.
    node = add2("u5h", kind="theorem", status="stated")
    node.meta["helpers"] = (
        "structure Helper where\n  F : Nat\n\n"
        "theorem helper_a : True := by\n  let F : Nat := 0\n  trivial\n\n"
        'local notation "ww" => weight')
    answers = {}
    kb2._record_used_nodes(node, "theorem u5h : True := helper_a")
    got = {d.name for d in store2.direct_deps(node.id)}
    check("a helper's `let F` and field `F` are no edge", "F" not in got)
    check("what a helper's notation names is an edge", "weight" in got)

    answers = None  # Lean cannot say: the text decides, as before
    node = add2("u6", kind="theorem", status="stated")
    kb2._record_used_nodes(node, "theorem u6 (F : Nat) : weight F = weight F := rfl")
    got = {d.name for d in store2.direct_deps(node.id)}
    check("when Lean cannot say, the text is the fallback", {"F", "weight"} <= got)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
