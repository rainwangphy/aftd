"""The proposing lane and the stating queue's three ways in: a pitch's checks,
the Referee's decision (a hard question is not vetoed for being hard), the
day's caps, the review item Codex does not take, when the lane starts a
session, and the order the formalize lane states in. No Lean and no API key
needed.

Run with `python3 tests/test_proposing.py`.
"""

from __future__ import annotations

import contextlib
import io
import json
import shutil
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.agents.referee import Review, finish  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.daemon import propose_due  # noqa: E402
from aftd.daily import Daily  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb.candidates import Candidates  # noqa: E402
from aftd.kb.inbox import Inbox  # noqa: E402
from aftd.kb.memory import Memory  # noqa: E402
from aftd.kb.open_problems import OpenProblems  # noqa: E402
from aftd.kb.paper_results import PaperResults  # noqa: E402
from aftd.pitch import pitch  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


class StubReferee:
    """Scores by the name: `*_hard` gets tractability 1, `*_known` novelty 1."""

    def __init__(self):
        self.calls = 0

    def score(self, *, topic, candidates, context):
        self.calls += 1
        out = []
        for c in candidates:
            s = {"significance": 4, "novelty": 4, "depth": 4, "tractability": 3}
            if c["name"].endswith("_hard"):
                s["tractability"] = 1
            if c["name"].endswith("_known"):
                s["novelty"] = 1
            out.append(finish(Review(name=c["name"], scores=s, comment="ok")))
        return out


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-proposing-"))
    (tmp / "platform" / "web").mkdir(parents=True)
    shutil.copy(ROOT / "platform" / "web" / "news.json", tmp / "platform" / "web" / "news.json")
    cfg = Config()
    cfg.root = tmp
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.log_dir = tmp / "logs"
    cfg.log_dir.mkdir()
    cfg.open_problems_md = tmp / "export" / "open-problems.md"
    cfg.claude_code = True
    cfg.propose_review = True  # section 2 checks the review path; 6 the default
    store = Store(cfg.db_path)
    store.upsert_topic("graphs", "tcs", "Graphs")
    store.add_node(name="cycle_power_bound", kind="theorem", topic="graphs",
                   statement="theorem cycle_power_bound : True", status="proved")
    exp = Memory(cfg, store).record_attempt(kind="experiment", outcome="ok", name="x",
                                            approach="small cases", meta={"code": "print(1)",
                                                                          "output": "1"})
    base = {"topic": "graphs", "source": "kb", "kb_basis": ["cycle_power_bound"],
            "pattern": "bridge", "rationale": "nobody knows", "evidence_ids": [exp],
            "question": "Does every cycle power with n vertices satisfy the bound for all n >= 5?"}
    lines: list[str] = []
    ref = StubReferee()

    print("1. a pitch's checks")
    bad = [dict(base, name="Bad Name"), dict(base, name="kb_without_basis", kb_basis=[]),
           dict(base, name="missing_basis_node", kb_basis=["no_such_node"]),
           dict(base, name="no_evidence_given", evidence_ids=[]),
           dict(base, name="unknown_source", source="dream"),
           dict(base, name="cycle_power_bound")]
    n = pitch(cfg, bad, log=lines.append, referee=ref)
    check("malformed pitches are refused unscored", n == 0 and ref.calls == 0, "\n".join(lines))
    check("each refusal says why", sum("REFUSED" in l for l in lines) == len(bad), "\n".join(lines))

    print("2. the Referee decides; hard is not a veto")
    lines.clear()
    good = [dict(base, name="cycle_power_good"), dict(base, name="cycle_power_hard"),
            dict(base, name="cycle_power_known"),
            dict(base, name="from_nowhere_q", source="scratch", kb_basis=[], evidence_ids=[],
                 no_computation="a structural question")]
    n = pitch(cfg, good, log=lines.append, referee=ref)
    cands = {c.name: c for c in Candidates(store).all()}
    check("good, hard and scratch pass; novelty 1 does not",
          n == 3 and set(cands) == {"cycle_power_good", "cycle_power_hard", "from_nowhere_q"},
          "\n".join(lines))
    check("the hard one is marked hard", cands["cycle_power_hard"].meta.get("hard") is True
          and cands["cycle_power_good"].meta.get("hard") is False)
    check("the source and basis are kept", cands["cycle_power_good"].meta.get("kb_basis")
          == ["cycle_power_bound"] and cands["from_nowhere_q"].meta.get("source") == "scratch")
    rq = [it for it in Inbox(store).items() if it.kind == "review_question"]
    check("each passed question waits for review", len(rq) == 3, str(rq))
    check("Codex does not take a question to review; Claude Code does",
          Inbox(store).next("t", agent="codex") is None
          and Inbox(store).next("t", agent="claude").kind == "review_question")
    q = store.conn.execute("SELECT outcome FROM attempts WHERE kind='question'").fetchall()
    check("every scored pitch is in memory", sorted(o for (o,) in q)
          == ["to_review", "to_review", "to_review", "vetoed"], str(q))
    lines.clear()
    pitch(cfg, [dict(base, name="cycle_power_good")], log=lines.append, referee=ref)
    check("a name pitched before is refused", "REFUSED" in lines[0], lines[0])

    print("3. the day's caps")
    cfg.propose_max_candidates = 4
    lines.clear()
    n = pitch(cfg, [dict(base, name="one_more_good"), dict(base, name="two_more_good")],
              log=lines.append, referee=ref)
    check("no more than propose_max_candidates pass a day", n == 1, "\n".join(lines))

    print("4. when the lane starts a session")
    state = tmp / "proposing.json"
    day = "2026-10-27"
    cfg.daemon_publish = "20:00"
    cfg.propose_max_candidates = 100
    check("a fresh day starts session 1", propose_due(cfg, day, state).startswith("start session 1"))
    state.write_text(json.dumps({"day": day, "starts": [time.time() - 600]}))
    check("not within the gap", "after the last" in propose_due(cfg, day, state))
    state.write_text(json.dumps({"day": day, "starts": [time.time() - cfg.propose_gap_minutes * 60 - 60]}))
    check("after the gap, the next", propose_due(cfg, day, state).startswith("start session 2"))
    state.write_text(json.dumps({"day": day, "starts": [1.0, 2.0, 3.0]}))
    check("not after the day's sessions", "started" in propose_due(cfg, day, state))
    state.write_text(json.dumps({"day": "2026-10-26", "starts": [1.0, 2.0, 3.0]}))
    (cfg.log_dir / ".inbox-cc.limited.codex").touch()
    check("not while Codex is at its limit", "usage limit" in propose_due(cfg, day, state))
    from aftd.daemon import propose_unstart
    t0 = time.time()
    state.write_text(json.dumps({"day": day, "starts": [t0 - 9 * 3600, t0 - 2]}))
    check("a session that failed at once does not count",
          propose_unstart(t0, cfg) and json.loads(state.read_text())["starts"] == [t0 - 9 * 3600])
    check("and nothing else is taken out", not propose_unstart(t0, cfg))

    print("5. the stating queue: adopted questions, then a list entry per two results")
    c = Candidates(store)
    adopted = c.adopt(c.get(cands["cycle_power_hard"].ref), by="claude", tractability=1)
    ops, prs = OpenProblems(store), PaperResults(store)
    e1 = ops.add(title="E1", statement="s " * 20, origin="stated", topic="graphs",
                 tractability=5, interest=5)
    e2 = ops.add(title="E2", statement="s " * 20, origin="stated", topic="graphs",
                 tractability=4, interest=4)
    rs = [prs.add(title=f"R{i}", statement="r " * 20, topic="graphs", tractability=4,
                  interest=5 - i) for i in range(4)]
    old = prs.add(title="Old", statement="r " * 20, topic="graphs", tractability=5, interest=5)
    store.conn.execute("UPDATE paper_results SET found_at=? WHERE id=?",
                       (time.time() - 20 * 86400, old.id))
    store.conn.commit()
    cfg.daily_formalize = 20
    d = Daily(cfg, log=lambda m: None, day="2026-10-27")
    d.store, d.problems = store, ops
    order: list[str] = []
    d.over_budget = lambda share=None: ""
    d._formalize_problem = lambda p: order.append(p.ref)
    d._formalize_result = lambda r, results: order.append(r.ref)
    d.formalize()
    want = [adopted.ref, e1.ref, rs[0].ref, rs[1].ref, e2.ref, rs[2].ref, rs[3].ref]
    check("adopted first (tractability 1 too), then entry, result, result",
          order == want, f"{order} != {want}")
    check("a result waiting over formalize_result_days is out of the queue", old.ref not in order)
    with contextlib.redirect_stdout(io.StringIO()):
        from aftd.kb import queues
        snap = queues.snapshot(store, ops)
    check("the queues count the three ways in",
          snap["adopted new questions without a Lean statement"]["size"] == 1
          and snap["list entries without a Lean statement"]["size"] == 2
          and snap["paper results without a Lean statement"]["size"] == 5, str(snap))

    print("6. without review, the Referee's pass adopts")
    cfg.propose_review = False
    cfg.propose_max_candidates = 100
    lines.clear()
    n = pitch(cfg, [dict(base, name="adopted_at_once_hard")], log=lines.append, referee=ref)
    cand = next(x for x in Candidates(store).all(status=None) if x.name == "adopted_at_once_hard")
    op = next(p for p in ops.all() if p.meta.get("candidate") == cand.ref)
    check("adopted at once, no review item", n == 1 and cand.status == "adopted"
          and not [it for it in Inbox(store).items() if it.ref == cand.ref], "\n".join(lines))
    check("rated by the Referee's scores", op.tractability == 1 and op.interest == 4,
          f"{op.tractability} {op.interest}")

    print("7. the blind gate, and Claude Code's areas")
    cfg.question_blind_floor = 2.5
    vote = lambda n, r: lambda q: {"naturalness": n, "reach": r, "headline": "h",  # noqa: E731
                                   "strongest_objection": "ad hoc" if n < 3 else "none"}
    calls = ref.calls
    lines.clear()
    n = pitch(cfg, [dict(base, name="contrived_question")], log=lines.append, referee=ref,
              panel=[("a", vote(2, 4)), ("b", vote(2, 4))])
    out = [tuple(r) for r in store.conn.execute(
        "SELECT outcome FROM attempts WHERE name='contrived_question'")]
    check("a contrived question stops before the Referee, and memory has it",
          n == 0 and ref.calls == calls and out == [("below_floor",)] and "ad hoc" in lines[0],
          f"{out} {lines}")
    n = pitch(cfg, [dict(base, name="natural_question")], log=lines.append, referee=ref,
              panel=[("a", vote(4, 3)), ("b", vote(3, 3))])
    cand = next((x for x in Candidates(store).all(status=None) if x.name == "natural_question"), None)
    check("a natural one goes on to the Referee, with its votes kept",
          n == 1 and cand.meta["blind"]["naturalness"] == 3.5, "\n".join(lines))

    def broken(q):
        raise RuntimeError("down")
    n = pitch(cfg, [dict(base, name="judge_is_down")], log=lambda m: None, referee=ref,
              panel=[("a", vote(5, 5)), ("b", broken)])
    check("a missing judge is not a pass, and the name stays free", n == 0
          and not store.conn.execute("SELECT 1 FROM attempts WHERE name='judge_is_down'").fetchone())
    cfg.question_blind_floor = 0.0
    from aftd.pitch import areas_for
    seen = [a for i in range(10) for a in areas_for(cfg, f"2026-12-{10 + i}")]
    check("every area comes up equally often", len(seen) == 30
          and {seen.count(a) for a in cfg.propose_areas} == {3}, str(seen))

    print("8. what became of the questions raised")
    from types import SimpleNamespace
    from aftd.kb import outcomes as oc
    ops = OpenProblems(store)
    store.add_node(name="adopted_main", kind="theorem", topic="graphs",
                   statement="theorem adopted_main : True", informal="x", status="proved")
    ops.link(ops.get(adopted.ref).id, "adopted_main", role="statement")
    post = SimpleNamespace(status="approved", problem={"ref": adopted.ref}, tier="medium")
    rows = oc.outcomes(store, [post], now=time.time() + 5 * 86400)
    mine = [o for o in rows if o.op == adopted.ref]
    check("an adopted question settled in Lean, with its post",
          len(mine) == 1 and mine[0].stage == "settled" and mine[0].posts == ["medium"], str(mine))
    md = oc.report(rows)
    check("the report groups by source and lists what paid off",
          "## By source" in md and adopted.ref in md and "medium" in md, md)

    print(f"\n{'all passed' if not FAILS else f'{FAILS} FAILED'}")
    return 1 if FAILS else 0


def test_main():
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
