"""Original questions are scored blind and only the best are kept.

Run with `python3 tests/test_referee.py` (no Lean, no API: the Referee's model
and the knowledge base are stubs).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.base import Tool, ToolOutcome
from aftd.agents.proposer import Proposer
from aftd.agents.referee import (AXIS_MISLABEL_FACTOR, Referee, Review, combine, finish,
                                 rank)
from aftd.config import Config
from aftd.kb import Store

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def scores(sig, nov, dep, tra):
    return {"significance": sig, "novelty": nov, "depth": dep, "tractability": tra}


class ScriptedLLM:
    """Answers each call with the next tool input (None: a reply with no tool use)."""

    def __init__(self, answers):
        self.answers = list(answers)
        self.prompts: list[str] = []

    def call(self, *, spec, system, messages, tools=None, agent="?", max_retries=5):
        self.prompts.append(messages[0]["content"])
        ans = self.answers.pop(0)
        if isinstance(ans, Exception):
            raise ans
        uses = [] if ans is None else [types.SimpleNamespace(name="submit_reviews", input=ans)]
        return types.SimpleNamespace(tool_uses=uses, message=types.SimpleNamespace(content="..."))


class FakeReferee:
    """Returns the reviews it is told to, by name, and remembers what it was shown."""

    def __init__(self, table: dict[str, Review], fail: bool = False):
        self.table = table
        self.fail = fail
        self.calls: list[list[dict]] = []
        self.spec = types.SimpleNamespace(model="stub")

    def score(self, *, topic, candidates, context):
        self.calls.append(candidates)
        if self.fail:
            return [Review(name=c["name"], error="RuntimeError") for c in candidates]
        return [finish(self._copy(c["name"])) for c in candidates]

    def _copy(self, name):
        r = self.table[name]
        return Review(name=name, scores=dict(r.scores), axis_ok=r.axis_ok,
                      axis_better=r.axis_better, corollary_of=r.corollary_of,
                      known_theorem=r.known_theorem, comment=r.comment)


class FakeMemory:
    def __init__(self):
        self.recorded: list[dict] = []
        self.runs: dict[int, dict] = {}

    def attempt(self, aid):
        return self.runs.get(aid)

    def last_attempt_id(self):
        return max(self.runs, default=0)

    def near(self, *a, **k):
        return []

    def record_attempt(self, **kw):
        self.recorded.append(kw)
        return len(self.recorded)

    def topic_failures_text(self, *a, **k):
        return ""

    def search_attempts(self, *a, **k):
        return []

    attempt_line = staticmethod(lambda a: str(a))


def make(referee, cfg: Config | None = None, refuse: set[str] = frozenset()):
    cfg = cfg or Config()
    cfg.roundtrip = False
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    added: list[dict] = []

    def add_declaration(**kw):
        if kw["name"] in refuse:
            return types.SimpleNamespace(ok=False, node=None, reason="not a research statement")
        added.append(kw)
        node = types.SimpleNamespace(id=f"n{len(added)}", name=kw["name"], status="stated")
        return types.SimpleNamespace(ok=True, node=node, reason="")

    kb = types.SimpleNamespace(store=store, env=types.SimpleNamespace(), cfg=cfg,
                               log=lambda m: None, memory=FakeMemory(),
                               add_declaration=add_declaration)
    p = Proposer(cfg, cfg.proposer, None, store, kb, None, roundtrip=None, referee=referee)
    p._topic = "fair_division"
    p._rounds = {}
    return p, kb, added


def q(name, baseline="arXiv:2601.00001 Thm 1", axis="new_assumption", **over):
    it = {"name": name, "kind": "theorem", "informal": f"{name} holds.",
          "provenance": "original", "source": "arXiv:2601.00001",
          "statement": f"theorem {name} : True", "difficulty": "hard", "interest": 5,
          "rationale": f"why {name}", "axis": axis, "baseline": baseline,
          "delta": f"what changed for {name}"}
    it.update(over)
    return it


def pitch(name, baseline="arXiv:2601.00001 Thm 1", axis="new_assumption", **over):
    it = {"name": name, "informal": f"{name} holds.", "axis": axis, "baseline": baseline,
          "delta": f"what changed for {name}", "rationale": f"why {name}",
          "source": "arXiv:2601.00001", "pattern": "parameter_gap",
          "no_computation": "a statement about measures"}
    it.update(over)
    return it


def main() -> int:
    print("[1] scores")
    check("all 5s combine to 5", abs(combine(scores(5, 5, 5, 5)) - 5) < 1e-9)
    check("all 3s combine to 3", abs(combine(scores(3, 3, 3, 3)) - 3) < 1e-9)
    known = finish(Review(name="k", scores=scores(5, 1, 5, 5)))
    check("a mean alone would pass a known result", known.score > 2.8, f"{known.score}")
    check("so a 1 on any dimension is a veto", known.veto == "novelty 1", known.veto)
    check("a candidate without a 1 is not vetoed", not finish(Review(name="x", scores=scores(2, 2, 2, 2))).veto)
    landmark = finish(Review(name="m", scores=scores(4, 2, 3, 3), known_theorem="Black 1948"))
    check("a known theorem is vetoed as an original question, whatever its score",
          landmark.score > 2.8 and "known theorem" in landmark.veto, f"{landmark.score} {landmark.veto}")
    check("and the agent is told to submit it as literature", "`literature`" in landmark.line())
    check("out-of-range scores are clamped", abs(combine(scores(9, 9, 9, 9)) - 5) < 1e-9)
    r = finish(Review(name="x", scores=scores(4, 4, 4, 4), corollary_of="det_mul"))
    check("a named corollary has novelty 1, whatever was written", r.scores["novelty"] == 1)
    r1 = finish(Review(name="x", scores=scores(4, 4, 4, 4)))
    r2 = finish(Review(name="y", scores=scores(4, 4, 4, 4), axis_ok=False))
    check("a mislabeled axis costs a fixed factor",
          abs(r2.score - r1.score * AXIS_MISLABEL_FACTOR) < 1e-9)
    a = finish(Review(name="a", scores=scores(4, 4, 4, 4)))
    b = finish(Review(name="b", scores=scores(4, 4, 4, 3)))
    c = finish(Review(name="c", scores=scores(4, 4, 3, 4)))
    order = [x.name for x in rank([a, b, c], {"a": "base1", "b": "base1", "c": "base2"})]
    check("a second variation of one baseline drops behind another baseline",
          order == ["a", "c", "b"], str(order))
    check("errors are not ranked",
          [x.name for x in rank([a, Review(name="e", error="X")], {})] == ["a"])

    print("\n[2] the Referee's call")
    cfg = Config()
    llm = ScriptedLLM([None, {"reviews": [
        {"name": "q1", **scores(4, 3, 3, 4), "axis_ok": True, "comment": "fine"},
        {"name": "`q2`", **scores(2, 1, 2, 5), "axis_ok": False, "axis_better": "new_setting",
         "corollary_of": "det_mul", "comment": "known"},
    ]}])
    ref = Referee(cfg, cfg.proposer, llm)
    cands = [{"name": "q1", "informal": "one", "statement": "theorem q1 : True",
              "axis": "converse", "baseline": "b", "delta": "d", "axis_check": "unknown"},
             {"name": "q2", "informal": "two", "statement": "theorem q2 : True",
              "axis": "stronger_result", "baseline": "b", "delta": "d"}]
    out = ref.score(topic="t", candidates=cands, context="## held\nstuff")
    check("asks again when the reply has no tool call", len(llm.prompts) == 2)
    check("one review per candidate, names matched", [r.name for r in out] == ["q1", "q2"])
    check("a backquoted name still matches", out[1].corollary_of == "det_mul")
    check("the score is computed, not taken", 0 < out[0].score <= 5 and out[1].scores["novelty"] == 1)
    check("the prompt carries the context and Lean's finding",
          "stuff" in llm.prompts[0] and "unknown" in llm.prompts[0])
    bad = Referee(cfg, cfg.proposer, ScriptedLLM([RuntimeError("down")])).score(
        topic="t", candidates=cands, context="")
    check("an API failure gives every candidate an error review, no exception",
          all(r.error for r in bad) and len(bad) == 2)

    print("\n[3] pitched, scored, and only then formalized")
    table = {
        "q_good": Review(name="q_good", scores=scores(4, 4, 3, 4), comment="good"),
        "q_ok": Review(name="q_ok", scores=scores(3, 3, 3, 3), comment="ok"),
        "q_weak": Review(name="q_weak", scores=scores(2, 2, 2, 4), comment="too close to the baseline"),
        "q_low": Review(name="q_low", scores=scores(2, 2, 2, 3), comment="minor"),
        "q_known": Review(name="q_known", scores=scores(5, 1, 5, 5), comment="this is Thm 3 of the source"),
    }
    ref = FakeReferee(table)
    p, kb, added = make(ref)
    out = p._pitch({"questions": [pitch("q_weak"), pitch("q_good"),
                                  pitch("q_ok", baseline="arXiv:2601.00002 Thm 4")]})
    check("the two best above the bar are approved", list(p._kept) == ["q_good", "q_ok"], str(list(p._kept)))
    check("nothing is inserted by pitching", added == [])
    check("the board and the approval come back", "APPROVED" in out.content
          and "Formalize exactly these" in out.content and "too close" in out.content, out.content)
    check("pitching does not end the call", not out.done)
    shown = ref.calls[0]
    check("the referee sees the question in words, no Lean and no self-assessment",
          all("statement" not in c and "interest" not in c and "difficulty" not in c for c in shown)
          and shown[0]["informal"])
    rec = {(r["name"], r["outcome"]) for r in kb.memory.recorded}
    check("the one not approved goes into memory at once", ("q_weak", "below_bar") in rec, str(rec))

    lemma = {"name": "weak_step", "kind": "theorem", "informal": "a step.",
             "provenance": "lemma", "source": "folklore", "statement": "theorem weak_step : True",
             "difficulty": "easy", "interest": 1}
    lit = {"name": "lit_fact", "kind": "theorem", "informal": "known.",
           "provenance": "literature", "source": "Moulin, Thm 2",
           "statement": "theorem lit_fact : True", "difficulty": "easy", "interest": 2}
    out = p._submit({"statements": [q("q_weak", depends_on=["weak_step"]), lemma,
                                    q("q_good", axis="converse"),
                                    q("q_ok", baseline="arXiv:2601.00002 Thm 4"), lit]})
    names = [x["name"] for x in added]
    check("the approved questions go in", "q_good" in names and "q_ok" in names, str(names))
    check("one formalized without approval is refused", "q_weak" not in names
          and "not approved" in out.content, out.content)
    check("its lemma is dropped with it", "weak_step" not in names, str(names))
    check("statements that do not compete are untouched", "lit_fact" in names)
    kept = next(x for x in added if x["name"] == "q_good")
    check("a kept question carries its review", kept["meta"]["review"]["comment"] == "good")
    check("the axis is the approved one, whatever the submission says",
          kept["meta"]["axis"] == "new_assumption", kept["meta"].get("axis"))
    rec = {(r["name"], r["outcome"]) for r in kb.memory.recorded}
    check("the kept ones are recorded with their node", ("q_good", "kept") in rec, str(rec))
    check("the batch with its questions ends the call", out.done)

    p, kb, added = make(FakeReferee(table))
    out = p._submit({"statements": [q("q_good")]})
    check("an original never pitched is refused, pointing at the pitch",
          added == [] and "pitch_questions" in out.content, out.content)
    p._pitch({"questions": [pitch("q_good")]})
    out = p._submit({"statements": [q("q_good", informal="Every graph has a perfect matching.")]})
    check("a formalization of a different question is refused",
          added == [] and "not the question that was approved" in out.content, out.content)
    out = p._submit({"statements": [q("q_good", informal="q_good holds, for every finite instance.")]})
    check("sharpened wording of the same question is fine", [x["name"] for x in added] == ["q_good"])
    check("and the pitched wording is kept beside it", added[0]["meta"].get("question") == "q_good holds.")

    pv, kbv, addedv = make(FakeReferee(table))
    outv = pv._pitch({"questions": [pitch("q_known")]})
    check("a vetoed question is not approved despite its score",
          not pv._kept and "vetoed" in outv.content, outv.content)
    check("and memory says why", kbv.memory.recorded[0]["outcome"] == "vetoed")

    from aftd.kb.candidates import Candidates
    from aftd.kb import OpenProblems
    pc, kbc, addedc = make(FakeReferee(table))
    pc._pitch_only = True
    out = pc._pitch({"questions": [pitch("q_good")]})
    cands = Candidates(pc.store)
    pending = cands.all(status="pending")
    check("pitch-only: an approved question goes to review and ends the call",
          out.done and [c.name for c in pending] == ["q_good"] and addedc == [], out.content)
    check("with its axis, delta and the referee's review",
          pending and pending[0].meta.get("baseline") and "score" in pending[0].meta.get("review", {}))
    op = cands.adopt(pending[0], by="claude", interest=4)
    fresh = OpenProblems(pc.store).get(op.ref)
    check("adopted, it joins the open-problem list, raised from the knowledge base",
          fresh is not None and fresh.origin == "proposed" and fresh.interest == 4
          and cands.get(pending[0].id).status == "adopted")

    print("\n[4] slots, re-pitching and budget")
    p, kb, added = make(FakeReferee(table))
    p._pitch({"questions": [pitch("q_good"), pitch("q_ok", baseline="arXiv:y")]})
    out = p._pitch({"questions": [pitch("q_low", baseline="arXiv:z")]})
    check("with both slots used, a new pitch is refused unscored",
          "already has 2 approved" in out.content and len(p.referee.calls) == 1, out.content)

    p, kb, added = make(FakeReferee(table))
    p._pitch({"questions": [pitch("q_weak"), pitch("q_low", baseline="arXiv:x")]})
    check("nothing above the bar: nothing approved", not p._kept)
    calls = len(p.referee.calls)
    p._pitch({"questions": [pitch("q_weak")]})
    check("an unchanged re-pitch is not scored again", len(p.referee.calls) == calls)
    check("and is not recorded twice",
          sum(1 for r in kb.memory.recorded if r["name"] == "q_weak") == 1)
    p._pitch({"questions": [pitch("q_weak", informal="q_weak holds for submodular valuations.")]})
    check("a revised pitch is scored again", len(p.referee.calls) == calls + 1)
    p._pitch({"questions": [pitch("q_good")]})
    check("a better question later in the call takes a slot", list(p._kept) == ["q_good"])

    cfg = Config()
    cfg.question_score_rounds = 1
    p, kb, added = make(FakeReferee(table), cfg)
    p._need_original = True
    p._pitch({"questions": [pitch("q_low", baseline="arXiv:x")]})
    out = p._pitch({"questions": [pitch("q_good")]})
    check("past the scoring budget a new pitch is refused", not p._kept and "spent" in out.content,
          out.content)
    check("and in a covered topic the call ends", out.done)

    p, kb, added = make(FakeReferee(table), refuse={"q_good"})
    p._pitch({"questions": [pitch("q_good"), pitch("q_ok", baseline="arXiv:y")]})
    p._submit({"statements": [q("q_good"), q("q_ok", baseline="arXiv:y")]})
    check("an approved question the knowledge base refuses frees its slot", "q_good" not in p._kept)
    check("and is recorded as refused once formalized",
          ("q_good", "refused_formalized") in {(r["name"], r["outcome"]) for r in kb.memory.recorded})
    out = p._pitch({"questions": [pitch("q_good")]})
    check("and cannot be pitched again in the call", "refused once formalized" in out.content,
          out.content)

    p, kb, added = make(FakeReferee(table))

    def fake_run(prompt, max_turns):
        p._pitch({"questions": [pitch("q_good"), pitch("q_ok", baseline="arXiv:y")]})
        p._submit({"statements": [q("q_good")]})  # q_ok never formalized
        return types.SimpleNamespace(ok=True, result={"accepted": []}, reason="")
    p.run = fake_run
    p.propose(topic="fair_division", topic_title="t", topic_desc="d", coverage="", existing="",
              frontier="", batch=4)
    rec = [(r["name"], r["outcome"]) for r in kb.memory.recorded]
    check("an approved question never formalized is recorded as unfinished",
          ("q_ok", "kept_unfinished") in rec and ("q_good", "kept_unfinished") not in rec, str(rec))
    p, kb, added = make(FakeReferee(table))

    def ends_on_budget(prompt, max_turns):
        p._submit({"statements": [{"name": "lit_a", "kind": "theorem", "informal": "a.",
                                   "provenance": "literature", "source": "Moulin",
                                   "statement": "theorem lit_a : True", "difficulty": "easy",
                                   "interest": 1}]})
        p._submit({"statements": [{"name": "lit_b", "kind": "theorem", "informal": "b.",
                                   "provenance": "literature", "source": "Moulin",
                                   "statement": "theorem lit_b : True", "difficulty": "easy",
                                   "interest": 1}]})
        return types.SimpleNamespace(ok=False, result=None, reason="turn budget exhausted")
    p.run = ends_on_budget
    run = p.propose(topic="fair_division", topic_title="t", topic_desc="d", coverage="",
                    existing="", frontier="", batch=4)
    check("a call ending on its budget still reports everything it inserted",
          [a["name"] for a in run.result["accepted"]] == ["lit_a", "lit_b"], str(run.result))

    p, kb, added = make(FakeReferee(table))
    wrapped = p._pitch_reminders([Tool("kb_search", "", {}, lambda a: ToolOutcome("found nothing"))])[0]
    due = max(8, p.cfg.proposer_max_turns // 3)
    p.tool_calls = [("kb_search", {})] * due
    check("before the pitch point a survey result is plain",
          wrapped.fn({}).content == "found nothing")
    p.tool_calls = [("kb_search", {})] * (due + 1)
    check("past it, the result carries a reminder to pitch", "[pitch]" in wrapped.fn({}).content)
    p.tool_calls.append(("pitch_questions", {}))
    check("once pitched, no more reminders", wrapped.fn({}).content == "found nothing")
    exempt = p._pitch_reminders([Tool("check_statement", "", {}, lambda a: ToolOutcome("ok"))])[0]
    p.tool_calls = [("kb_search", {})] * (due + 1)
    check("formalization tools are left alone", exempt.fn({}).content == "ok")
    p.tool_calls = [("kb_search", {})] * (due + p.PITCH_GRACE + 1)
    ran = []
    closed = p._pitch_reminders([Tool("kb_search", "", {}, lambda a: ran.append(1) or ToolOutcome("x"))])[0]
    out = closed.fn({})
    check("past the grace, survey tools are closed without running",
          out.is_error and "closed" in out.content and not ran, out.content)
    check("formalization tools stay open even then", exempt.fn({}).content == "ok")
    p.tool_calls.append(("pitch_questions", {}))
    check("and survey reopens once pitched", closed.fn({}).content == "x" and ran)

    cfg = Config()
    cfg.question_score_rounds = 1
    p, kb, added = make(FakeReferee({"q_lit": Review(name="q_lit", scores=scores(4, 2, 3, 3),
                                                     known_theorem="Black 1948", comment="classical")}), cfg)
    p._need_original = True
    out = p._pitch({"questions": [pitch("q_lit")]})
    check("a known theorem found: the call does not end, it is sent to literature",
          not out.done and "as `literature`" in out.content, out.content)

    print("\n[5] the referee down, or switched off")
    p, kb, added = make(FakeReferee(table, fail=True))
    out = p._pitch({"questions": [pitch("q_good"), pitch("q_ok", baseline="arXiv:y"),
                                  pitch("q_weak", baseline="arXiv:z")]})
    check("nothing is approved unscored", list(p._kept) == [], str(list(p._kept)))
    check("and the agent is told to pitch again",
          "could not run" in out.content and "pitch it again" in out.content, out.content)
    p._submit({"statements": [q("q_good")]})
    check("an unscored original is not inserted", added == [], str(added))
    p, kb, added = make(None)
    check("no referee: no pitch tool", "pitch_questions" not in [t.name for t in p.tools()])
    p._submit({"statements": [q("q_good"), q("q_ok", baseline="arXiv:y"), q("q_weak", baseline="arXiv:z")]})
    check("and originals go in on the gates alone", len(added) == 3)
    cfg = Config()
    cfg.question_scoring = False
    p, kb, added = make(FakeReferee(table), cfg)
    p._submit({"statements": [q("q_good"), q("q_weak", baseline="arXiv:z")]})
    check("scoring off in the config: likewise", len(added) == 2 and not p.referee.calls)

    print("\n[6] compute before conjecturing")
    good = Review(name="x", scores=scores(4, 4, 4, 4), comment="ok")
    table6 = {n: good for n in ("q_pat", "q_blind", "q_fake", "q_old", "q_data")}
    p, kb, added = make(FakeReferee(table6))

    def run(aid, agent="proposer", outcome="ok"):
        kb.memory.runs[aid] = {"id": aid, "kind": "experiment", "agent": agent, "outcome": outcome,
                               "approach": "max avd for n <= 6",
                               "meta": {"code": "#eval maxAvd 6", "output": "13/3"}}
    run(5)
    p._experiment_floor = p._last_attempt_id()
    run(6)
    out = p._pitch({"questions": [
        pitch("q_pat", pattern=""),
        pitch("q_blind", no_computation=""),
        pitch("q_fake", no_computation="", evidence_ids=[99]),
        pitch("q_old", no_computation="", evidence_ids=[5]),
        pitch("q_data", no_computation="", evidence_ids=[6], pattern="small_cases"),
    ]})
    shown = [c["name"] for c in p.referee.calls[0]] if p.referee.calls else []
    check("a pitch must name its pattern", "q_pat: name the `pattern`" in out.content, out.content)
    check("no computation and no reason why: refused before the referee",
          "q_blind: no computation behind it" in out.content and "q_blind" not in shown)
    check("an experiment that never ran is not evidence", "q_fake: `evidence_ids` 99" in out.content)
    check("nor one run before this call", "q_old: `evidence_ids` 5" in out.content)
    check("only the pitch with its computation reaches the referee", shown == ["q_data"], str(shown))
    cand = p.referee.calls[0][0] if p.referee.calls else {}
    check("the referee gets the code and the output, not just the claim",
          cand.get("experiments") == [{"question": "max avd for n <= 6",
                                        "code": "#eval maxAvd 6", "output": "13/3",
                                        "language": "lean"}]
          and cand.get("pattern") == "small_cases", str(cand))
    llm = ScriptedLLM([{"reviews": [{"name": "q_data", **scores(3, 3, 3, 3), "axis_ok": True,
                                     "comment": "c"}]}])
    Referee(Config(), Config().proposer, llm).score(topic="t", candidates=[cand], context="")
    check("and its prompt shows them", "#eval maxAvd 6" in llm.prompts[0]
          and "13/3" in llm.prompts[0] and "Found by: small_cases" in llm.prompts[0])

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
