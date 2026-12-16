"""The interpreter: proofs explained in words. No Lean and no API key needed."""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config, ModelSpec
from aftd.agents.interpreter import (
    Interpretation,
    Interpreter,
    Step,
    TacticStep,
    check_grounding,
    coverage_lines,
    is_placeholder,
    line_ranges,
    interpretable,
    names_in,
    numbered,
)
from aftd.lean import CheckResult, Diagnostic, LeanEnv
from aftd.lean import ReplResponse
from aftd.kb import Store

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(
        ("  PASS  " if cond else "  FAIL  ")
        + label
        + (f"   {detail}" if detail and not cond else "")
    )
    if not cond:
        FAILS += 1


class ScriptedLLM:
    """Answers each call from a queue of tool inputs, and records what it saw."""

    def __init__(self, answers):
        self.answers = list(answers)
        self.calls: list[list[dict]] = []
        self.specs: list[ModelSpec] = []

    def call(self, *, spec, system, messages, tools=None, agent="?", **kw):
        self.calls.append([dict(m) for m in messages])
        self.specs.append(spec)
        block = types.SimpleNamespace(
            type="tool_use", id=f"t{len(self.calls)}", name="submit_interpretation",
            input=self.answers.pop(0),
        )
        self.tools = [t["name"] for t in tools]
        msg = types.SimpleNamespace(content=[block], stop_reason="tool_use", usage=None)
        return types.SimpleNamespace(
            message=msg, text="", tool_uses=[block], stop_reason="tool_use", usage=None
        )


class FakeEnv:
    """Stands in for `LeanEnv`: a canned tactic trace and canned `#check`s."""

    def __init__(self, tactics, checks):
        self.tactics = tactics
        self.checks = checks
        self.sources: list[str] = []

    def elaborate(self, source, *, all_tactics=False, **kw):
        self.sources.append(source)
        if all_tactics:
            return CheckResult(ok=True, tactics=self.tactics)
        diags = []
        for i, line in enumerate(source.split("\n"), 1):
            name = line.removeprefix("#check @")
            if name in self.checks:
                diags.append(Diagnostic("information", i, 0, self.checks[name]))
            else:
                diags.append(Diagnostic("error", i, 0, f"unknown constant {name}"))
        return CheckResult(ok=False, diagnostics=diags)


PROOF = """\
:= by
  intro h
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ h
  simp [Finset.card_union_le] at hc"""

GOOD = {
    "summary": "Suppose it were computable; the recursion theorem gives a "
    "program that contradicts itself.",
    "steps": [
        {"start_line": 3, "end_line": 3, "claim": "assume it",
         "explanation": "for contradiction"},
        {"start_line": 4, "end_line": 5, "claim": "a fixed point, and a clash",
         "explanation": "Kleene's theorem, then arithmetic",
         "lemmas": ["fixed_point₂", "Finset.card_union_le"]},
    ],
    "glossary": [{"name": "Nat.Partrec.Code.fixed_point₂", "meaning": "Kleene"}],
}


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-interp-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    store = Store(cfg.db_path)
    node = store.add_node(
        name="diag_undecidable",
        kind="theorem",
        topic="computability",
        statement="theorem diag_undecidable : ¬ Foo",
        informal="The diagonal problem is undecidable.",
        doc="Undecidable.",
        proof=PROOF,
        status="proved",
    )
    src = node.source()
    lines = src.rstrip("\n").split("\n")
    # 1 doc, 2 statement + `:= by`, 3 intro, 4 obtain, 5 simp
    check("source layout the tests assume", len(lines) == 5, src)

    print("1. names_in: dotted suffixes and Mathlib's unicode")
    ns = names_in(src)
    check("full name", "Nat.Partrec.Code.fixed_point₂" in ns)
    check("namespace dropped", "fixed_point₂" in ns and "Code.fixed_point₂" in ns)
    check("a name that is not there is absent", "Nat.card_le" not in ns)

    print("2. coverage: which lines an explanation must account for")
    cov = coverage_lines(src, node, None)
    check("without a trace: every non-trivial proof line", cov == {3, 4, 5}, str(cov))
    trace = [TacticStep(3, 3, "intro h", "⊢ ¬Foo"), TacticStep(5, 5, "simp", "")]
    check(
        "with a trace: exactly where tactics start",
        coverage_lines(src, node, trace) == {3, 5},
    )
    helper = store.add_node(
        name="with_helper", kind="theorem", topic="t", statement="theorem with_helper : P",
        proof=":= by\n  exact aux", status="proved",
        meta={"helpers": "theorem aux : P := by\n  trivial"},
    )
    hcov = coverage_lines(helper.source(), helper, None)
    check("helper lemmas are part of what must be explained", {1, 2} <= hcov, str(hcov))

    print("3. the mechanical grounding check")
    it = Interpretation(name="x", summary=GOOD["summary"],
                        steps=[Step.from_dict(s) for s in GOOD["steps"]],
                        glossary={"Nat.Partrec.Code.fixed_point₂": "Kleene"})
    check("a grounded explanation passes", check_grounding(it, src, cov) == [],
          str(check_grounding(it, src, cov)))

    bad = Interpretation(name="x", summary="s", steps=[
        Step(3, 3, "a", "b"), Step(4, 9, "c", "d", lemmas=["Nat.card_le_card"])])
    issues = check_grounding(bad, src, cov)
    check("a line past the end is caught", any("lines 4–9" in i for i in issues), str(issues))
    check("an invented lemma is caught",
          any("`Nat.card_le_card`" in i for i in issues), str(issues))

    gap = Interpretation(name="x", summary="s", steps=[Step(3, 3, "a", "b")])
    issues = check_grounding(gap, src, cov)
    check("an unexplained tactic is caught",
          any("line(s) 4–5" in i for i in issues), str(issues))

    lazy = Interpretation(name="x", summary="Test summary.", steps=[
        Step(s.start_line, s.end_line, "test", "test") for s in it.steps])
    issues = check_grounding(lazy, src, cov)
    check("a placeholder summary is caught", any("placeholder" in i and "summary" in i
                                                  for i in issues), str(issues))
    check("a placeholder step is caught", any(i.startswith("step 1 is a placeholder")
                                               for i in issues), str(issues))
    echo = Interpretation(name="x", summary=GOOD["summary"], steps=[
        Step(s.start_line, s.end_line, "sum_filter_fst", "sum_filter_fst") for s in it.steps])
    check("an explanation that repeats its claim is caught",
          any("only repeats" in i for i in check_grounding(echo, src, cov)))
    check("a real summary that mentions testing is not",
          not any("placeholder" in i for i in check_grounding(Interpretation(
              name="x", summary="Testing every case shows the bound.", steps=it.steps), src, cov)))

    trial = ["dummy summary", "Step 1", "explanation 2", "foo", "7", "...", "The rest of the proof.",
             "dummy summary that is not a placeholder but explains the three-arm star",
             "Test summary: the codes are lifted to homogeneous polynomials.",
             "A real summary sketch to test coverage. The proof constructs gadget matroids.",
             "This is a proof sketch to see what lines the checker accepts."]
    check("trial text is caught, however it is worded",
          all(is_placeholder(x) for x in trial), str([x for x in trial if not is_placeholder(x)]))
    real = ["Contradiction.", "By computation.", "n = 2", "|A| ≤ k", "By induction on n.", "grid_step",
            "The voters assigned to none (dummy voters) number n / (k + 1).",
            "For a zero-test transition on either counter, the first step is forced.",
            "We test the infimum against the trivial protocol.",
            "It suffices to check the coverage condition for eight values of n.",
            "The checker accepts the 23-triad decomposition, so every test step succeeds."]
    check("real text is not", not any(is_placeholder(x) for x in real),
          str([x for x in real if is_placeholder(x)]))
    check("a claim may be a heading, an explanation may not",
          not is_placeholder("Main theorem", prose=False) and is_placeholder("Main theorem."))
    check("lines are listed as ranges", line_ranges({3, 4, 5, 9}) == "3–5, 9")

    order = Interpretation(name="x", summary="s", steps=[
        Step(4, 5, "a", "b"), Step(3, 3, "c", "d")])
    check("steps out of order are caught",
          any("source order" in i for i in check_grounding(order, src, cov)))

    qual = Interpretation(name="x", summary="s", steps=[
        Step(3, 5, "a", "b", lemmas=["Finset.card_le_univ"])])
    check("a qualified name Lean resolved counts as present",
          check_grounding(qual, src, cov, {"Finset.card_le_univ"}) == [])
    check("an empty explanation is not ok",
          not Interpretation(name="x").ok and bool(check_grounding(Interpretation(name="x"), src, cov)))

    print("4. explain: a failed check goes back as feedback")
    invented = dict(GOOD, glossary=[{"name": "Nat.Partrec.Code.kleene", "meaning": "?"}])
    llm = ScriptedLLM([invented, GOOD])
    res = Interpreter(cfg, llm, store).explain(node)
    check("the second round passes", res.ok and res.rounds == 2, str(res.issues))
    check("without Lean the only tool is the terminal one",
          llm.tools == ["submit_interpretation"])
    check("without Lean it says it worked from text", res.grounding == "text")
    first = llm.calls[0][0]["content"]
    check("the model is shown numbered source", numbered(src) in first)
    check("and the English statement", node.informal in first)
    check("and told goal states were not available", "Not available" in first)
    fb = llm.calls[1][-1]["content"]
    check(
        "feedback answers the tool call and names the invented lemma",
        isinstance(fb, list) and fb[0]["type"] == "tool_result"
        and fb[0]["tool_use_id"] == "t1" and "Nat.Partrec.Code.kleene" in fb[0]["content"],
        str(fb),
    )
    check("it is keyed to the source it explains", res.source_hash and res.is_current(node))

    llm = ScriptedLLM([invented, invented])
    res = Interpreter(cfg, llm, store).explain(node)
    check("out of rounds: kept, flagged, failures attached",
          not res.ok and res.rounds == 2 and any("kleene" in i for i in res.issues))

    cfg1 = Config()
    cfg1.db_path = cfg.db_path
    cfg1.interpreter_max_rounds = 1
    llm = ScriptedLLM([invented])
    Interpreter(cfg1, llm, store).explain(node)
    check("one round means one call", len(llm.calls) == 1)

    print("5. storage and staleness")
    res = Interpreter(cfg, ScriptedLLM([GOOD]), store, language="简体中文").explain(node)
    store.update(node.id, meta={**node.meta, "interpretation": res.to_meta()})
    stored = Interpretation.of(store.get(node.id))
    check("a stored explanation round-trips",
          stored is not None and stored.steps == res.steps and stored.language == "简体中文")
    store.update(node.id, proof=PROOF.replace("intro h", "intro hh"))
    check("a changed proof makes it stale", Interpretation.of(store.get(node.id)) is None)
    store.update(node.id, proof=PROOF)

    md = res.to_markdown(src)
    check("markdown shows the step's own Lean lines",
          "  obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ h" in md)
    check("and says it is not machine-checked", "not itself machine-checked" in md)
    check("and says it had no goal states", "no goal states were available" in md)

    print("6. definitions are not interpreted")
    d = store.add_node(name="Foo", kind="def", topic="t", statement="def Foo : Prop",
                       proof=":= True", status="proved")
    check("a def has no argument to explain", not interpretable(d))
    llm = ScriptedLLM([])
    res = Interpreter(cfg, llm, store).explain(d)
    check("and costs no call", not llm.calls and not res.ok)

    print("7. grounded in Lean: the trace and the #checks")
    tactics = [
        {"pos": {"line": 4, "column": 2}, "endPos": {"line": 4, "column": 9},
         "tactic": "intro h", "goals": "⊢ ¬Foo", "usedConstants": ["Not"]},
        {"pos": {"line": 5, "column": 2}, "endPos": {"line": 5, "column": 50},
         "tactic": "obtain ⟨c, hc⟩ := Nat.Partrec.Code.fixed_point₂ h",
         "goals": "h : Foo\n⊢ False",
         "usedConstants": ["Nat.Partrec.Code.fixed_point₂", "AFTDInterpret.aux"]},
        {"pos": {"line": 6, "column": 2}, "endPos": {"line": 6, "column": 40},
         "tactic": "simp [Finset.card_union_le] at hc", "goals": "⊢ False",
         "usedConstants": []},
    ]
    env = FakeEnv(tactics, {
        "Nat.Partrec.Code.fixed_point₂": "Nat.Partrec.Code.fixed_point₂ : ∀ ...",
        "Finset.card_union_le": "Finset.card_union_le : #(s ∪ t) ≤ #s + #t",
    })
    llm = ScriptedLLM([GOOD])
    interp = Interpreter(cfg, llm, store, env=env)
    res = interp.explain(node)
    check("the copy is elaborated inside a namespace",
          env.sources[0].startswith("namespace AFTDInterpret\n"))
    tr = interp.trace(src)
    check("positions are shifted back by the namespace line",
          [t.line for t in tr] == [3, 4, 5], str([t.line for t in tr]))
    check("the namespace is stripped from used constants", "aux" in tr[1].used)
    check("grounded in goals", res.grounding == "goals" and res.ok, str(res.issues))
    check("with Lean it may also look things up", "lean_check" in llm.tools)
    prompt = llm.calls[0][0]["content"]
    check("the model sees each goal state", "h : Foo" in prompt and "line 4:" in prompt)
    check("and each lemma's real type",
          "Finset.card_union_le : #(s ∪ t) ≤ #s + #t" in prompt)
    check("a simp lemma, absent from usedConstants, is still checked",
          "#check @Finset.card_union_le" in env.sources[1])

    print("8. plumbing")
    from aftd.agents.base import Agent
    check("the interpreter is an agent", issubclass(Interpreter, Agent))
    llm = ScriptedLLM([invented, invented])
    Interpreter(cfg, llm, store).explain(node)
    check("a refusal is logged like any agent's tool call",
          any(r["kind"] == "tool_call" for r in store.conn.execute(
              "SELECT kind FROM events WHERE agent='interpret'")))
    check("no interpreter model configured: the verifier's is used",
          Interpreter(Config(), None, store).spec.model == Config().verifier.model)
    resp = ReplResponse(messages=[{"severity": "info", "pos": {"line": 1, "column": 0},
                                   "data": "foo : Nat"}])
    check("the REPL's `info` severity is read as information",
          LeanEnv._diags(resp)[0].severity == "information")

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


def test_main():
    """So pytest runs the script too (it has no test functions of its own)."""
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
