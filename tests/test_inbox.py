"""Claude Code's inbox: handing up, the order items are worked in, taking,
closing, leases, when a session is due, and the agents' hand-ups. No Lean and
no API key needed.

Run with `python3 tests/test_inbox.py`.
"""

from __future__ import annotations

import contextlib
import io
import os
import sys
import tempfile
import time
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import inbox as ib  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-inbox-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    store = Store(cfg.db_path)
    inbox = ib.Inbox(store)

    print("1. handing up, in order")
    a = inbox.add("prove", "some_lemma", why="split twice, still stuck", from_agent="prover")
    check("an item is open, with why", a.status == "open" and a.why == "split twice, still stuck")
    check("handing the same thing up again is a no-op",
          inbox.add("prove", "some_lemma", why="again").id == a.id and len(inbox.items()) == 1)
    inbox.add("pose", "pose", why="the day's questions")
    inbox.add("state", "OP-7", why="needs a definition", priority=12)
    inbox.add("state", "OP-8", why="two tries", priority=4)
    inbox.add("review_post", "a-post", why="new result", urgent=True)
    order = [(x.kind, x.ref) for x in inbox.items()]
    check("urgent first", order[0] == ("review_post", "a-post"), str(order))

    from aftd.kb.open_problems import OpenProblems
    ops = OpenProblems(store)
    big = ops.add(title="Big", statement="s " * 20, origin="stated", topic="graphs",
                  tractability=5, interest=5)
    small = ops.add(title="Small", statement="s " * 20, origin="stated", topic="graphs",
                    tractability=1, interest=2)
    inbox.add("state", small.ref, why="x")
    inbox.add("state", big.ref, why="x")
    order = [x.ref for x in inbox.items() if not x.urgent]
    check("then by worth, whatever the kind: a promising entry first, a side lemma "
          "and a long shot after the day's questions",
          order.index(big.ref) < order.index("pose") < order.index("some_lemma")
          < order.index(small.ref), str(order))
    for ref in (big.ref, small.ref):
        inbox.close(inbox.pending("state", ref), "done", "test")

    print("2. taking and closing")
    first = inbox.next(by="Claude Code")
    check("next takes the urgent one", first.ref == "a-post" and first.status == "taken")
    second = inbox.next(by="x")
    check("a taken item is not taken twice", second.ref != "a-post" and second.status == "taken")
    check("only urgent: none left", inbox.next(by="x", urgent_only=True) is None)
    inbox.close(first, "done", "approved")
    check("closed with its note", inbox.get(first.id).status == "done"
          and inbox.pending("review_post", "a-post") is None)
    store.conn.execute("UPDATE inbox SET taken_at=? WHERE id=?", (time.time() - 7 * 3600, second.id))
    store.conn.commit()
    check("a lease run out makes the item open again",
          next(x for x in inbox.items() if x.id == second.id).status == "open")

    print("3. when a session is due")
    noon = time.mktime(time.strptime("2026-10-21 12:00", "%Y-%m-%d %H:%M"))
    night = time.mktime(time.strptime("2026-10-21 23:00", "%Y-%m-%d %H:%M"))
    check("in hours", ib.in_hours("11:30-19:30", noon) and not ib.in_hours("11:30-19:30", night))
    check("past midnight", ib.in_hours("22:00-06:00", night) and not ib.in_hours("22:00-06:00", noon))
    check("always", ib.in_hours("always", night))
    cfg.cc_hours = "11:30-19:30"
    cfg.cc_start_backlog = 3
    check("items in hours: due", "in its hours (11:30-19:30)" in ib.session_due(inbox, cfg, noon))
    cfg.cc_start_backlog = 50
    check("but not for fewer than cc_start_backlog", ib.session_due(inbox, cfg, noon) == "")
    cfg.cc_start_backlog = 3
    check("out of hours: not due", ib.session_due(inbox, cfg, night) == "")
    cfg.codex_hours = "always"
    check("but Codex, in its own hours, is", "in its hours (always)"
          in ib.session_due(inbox, cfg, night, agent="codex"))
    inbox.add("review_post", "b-post", why="new result", urgent=True)
    check("an urgent item: due at any hour", "urgent" in ib.session_due(inbox, cfg, night))
    cfg.claude_code = False
    check("without Claude Code never", ib.session_due(inbox, cfg, noon) == "")
    cfg.claude_code = True
    cfg.cc_parallel, cfg.cc_parallel_backlog = 2, 10
    for it in inbox.items():
        if it.urgent:
            inbox.close(it, "done", "test")
    check("no second session for a short inbox", ib.session_due(inbox, cfg, noon, busy=1) == "")
    for i in range(10):
        inbox.add("prove", f"backlog_{i}", why="x")
    check("a second session for a backlog",
          "1 session(s) running" in ib.session_due(inbox, cfg, noon, busy=1))
    inbox.add("review_post", "b-post", why="new result", urgent=True)
    check("never more than cc_parallel", ib.session_due(inbox, cfg, noon, busy=2) == "")
    check("at night a second only for a second urgent item",
          ib.session_due(inbox, cfg, night, busy=1) == "")

    print("4. the agents hand up a proof")
    from aftd.orchestrator import Orchestrator

    n = store.add_node(name="hard_one", kind="theorem", topic="graphs",
                       statement="theorem hard_one : True", status="stuck")
    logs: list[str] = []
    verdict = ["worth_it", ""]
    rejected: list = []
    fake = types.SimpleNamespace(cfg=cfg, store=store, log=logs.append,
                                 _triage_hand_up=lambda node, tried: tuple(verdict),
                                 kb=types.SimpleNamespace(
                                     reject=lambda node, why: rejected.append((node.name, why)) or True,
                                     memory=types.SimpleNamespace(
                                     record_attempt=lambda **kw: None,
                                     attempts=lambda **kw: [{"kind": "prove", "outcome": "failed",
                                                             "approach": "induction on n"}])))
    check("handed up", Orchestrator._hand_up_proof(fake, store.get(n.id), "out of reach"))
    m = store.get(n.id)
    it = inbox.pending("prove", "hard_one")
    check("the Prover leaves it alone while it waits",
          m.meta.get("assigned_prover") == "claude" and m.status == "stated")
    check("the item says what was tried", it is not None and "induction on n" in it.tried, str(it))
    check("only once: returned, it is retired as before",
          not Orchestrator._hand_up_proof(fake, store.get(n.id), "again"))
    crux = store.add_node(name="the_crux", kind="theorem", topic="graphs",
                          statement="theorem the_crux : True", status="stuck")
    verdict[:] = ["open_crux", "settling it settles OP-9"]
    check("triage: an open problem's crux is not handed up, it is parked with why",
          Orchestrator._hand_up_proof(fake, store.get(crux.id), "out of reach")
          and inbox.pending("prove", "the_crux") is None
          and rejected == [("the_crux", "not handed up (open crux): settling it settles OP-9")],
          str(rejected))
    sus = store.add_node(name="suspect", kind="theorem", topic="graphs",
                         statement="theorem suspect : True", status="stuck")
    verdict[:] = ["likely_false", "n = 2 fails."]
    Orchestrator._hand_up_proof(fake, store.get(sus.id), "out of reach")
    it2 = inbox.pending("prove", "suspect")
    check("one suspected false goes up flagged", it2 is not None and "suspects it is false" in it2.why)
    posed = store.add_node(name="posed_q", kind="theorem", topic="graphs",
                           statement="theorem posed_q : True", status="stuck")
    verdict[:] = ["posed_open", "Sec. 6 asks it."]
    Orchestrator._hand_up_proof(fake, store.get(posed.id), "out of reach")
    it3 = inbox.pending("prove", "posed_q")
    check("one its source poses as open still goes up, as a research question",
          it3 is not None and "research question" in it3.why)
    verdict[:] = ["worth_it", ""]
    cfg.claude_code = False
    n2 = store.add_node(name="hard_two", kind="theorem", topic="graphs",
                        statement="theorem hard_two : True", status="stuck")
    check("without Claude Code nothing is handed up",
          not Orchestrator._hand_up_proof(fake, store.get(n2.id), "x"))
    cfg.claude_code = True

    print("5. Claude Code returns one")
    from aftd import cli

    cfg.root = tmp
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rc = cli.cmd_inbox(types.SimpleNamespace(action="return", ident=it.tag, note="",
                                                 urgent=False, by="x", verbose=False), cfg)
    check("not without why", rc == 1 and "--note" in out.getvalue())
    with contextlib.redirect_stdout(io.StringIO()):
        rc = cli.cmd_inbox(types.SimpleNamespace(action="return", ident=it.tag,
                                                 note="false for n = 4; refuted",
                                                 urgent=False, by="x", verbose=False), cfg)
    m = store.get(n.id)
    check("a returned statement goes back to the agents",
          rc == 0 and m.meta.get("assigned_prover") == "agents"
          and inbox.get(it.id).status == "returned", str(m.meta))
    post = inbox.pending("review_post", "b-post")
    with contextlib.redirect_stdout(io.StringIO()):
        rc = cli.cmd_inbox(types.SimpleNamespace(action="return", ident=post.tag, note="later",
                                                 urgent=False, by="x", verbose=False), cfg)
    check("a review is not returned: it ends in a decision", rc == 1)

    def run(action, ident, note=""):
        with contextlib.redirect_stdout(io.StringIO()):
            return cli.cmd_inbox(types.SimpleNamespace(action=action, ident=ident, note=note,
                                                       urgent=False, by="x", verbose=False), cfg)
    check("reopen is only for one returned", run("reopen", post.tag) == 1)
    rc = run("reopen", it.tag, "outline: count both cuts")
    m, again = store.get(n.id), inbox.get(it.id)
    check("a returned item reopened waits for Claude Code again, with the note",
          rc == 0 and again.status == "open" and again.closed_at == 0
          and "outline: count both cuts" in again.tried
          and m.meta.get("assigned_prover") == "claude" and "returned" not in m.meta,
          f"{again} {m.meta}")
    took = inbox.next(by="Claude Code")
    rc = run("release", took.tag, "no time left")
    check("one taken and not worked is released", rc == 0
          and inbox.get(took.id).status == "open" and "no time left" in inbox.get(took.id).tried)
    check("release is only for one taken", run("release", took.tag) == 1)
    th = inbox.add("prove", "thread_step", why="x")
    check("thread names its RT-n", run("thread", th.tag, "in the thread") == 1)
    rc = run("thread", th.tag, "worked in RT-3")
    check("an item worked in a thread is threaded, not returned",
          rc == 0 and inbox.get(th.id).status == "threaded"
          and not inbox.returned("prove", "thread_step"))
    it = inbox.get(it.id)
    run("return", it.tag, "false for n = 4; refuted")

    unproved = inbox.add("prove", "still_open_one", why="x")
    store.add_node(name="still_open_one", kind="theorem", topic="graphs",
                   statement="theorem still_open_one : True", status="stuck")
    with contextlib.redirect_stdout(io.StringIO()):
        rc = cli.cmd_inbox(types.SimpleNamespace(action="done", ident=unproved.tag,
                                                 note="parked: out of reach", urgent=False,
                                                 by="x", verbose=False), cfg)
    check("an unproved statement is not done: it is returned", rc == 1
          and inbox.get(unproved.id).status == "open")
    inbox.close(inbox.get(unproved.id), "done", "cleared for this test")

    store.add_node(name="refuted_one", kind="theorem", topic="graphs",
                   statement="theorem refuted_one : False", status="stuck",
                   meta={"disproved_by": "not_refuted_one"})
    store.add_node(name="not_refuted_one", kind="theorem", topic="graphs",
                   statement="theorem not_refuted_one : True", status="proved")
    for kind in ("prove", "deep"):
        refuted = inbox.add(kind, "refuted_one", why="stale proof request")
        rc = run("done", refuted.tag, "exact negation proved")
        check(f"a refuted {kind} item can be marked done",
              rc == 0 and inbox.get(refuted.id).status == "done")

    print("6. memory keeps what is open")
    from aftd.kb.memory import Memory

    mem = Memory(cfg, store)
    opened = {d["name"] for d in mem.open_items()}
    check("everything handed up and not done is open in memory",
          {"OP-7", "OP-8", "pose", "b-post", "hard_one"} <= opened
          and "a-post" not in opened, str(opened))
    check("returned unresolved, it stays open, with why",
          any(d["name"] == "hard_one" and "false for n = 4" in d["approach"]
              for d in mem.open_items()))
    store.update(n.id, status="proved")
    check("a statement proved since is not open", "hard_one" not in
          {d["name"] for d in mem.open_items()})
    check("memory search shows what is open", "Open: handed up" in mem.search_all("OP-7"))

    print("7. settled elsewhere: withdrawn")
    for it in inbox.items():
        inbox.close(it, "done", "cleared for this test")
    gone = store.add_node(name="proved_meanwhile", kind="theorem", topic="graphs",
                          statement="theorem proved_meanwhile : True", status="stated")
    inbox.add("prove", "proved_meanwhile", why="stuck")
    inbox.add("prove", "still_hard", why="stuck")
    store.update(gone.id, status="proved")
    took = inbox.next(by="Claude Code")
    check("next skips what was proved meanwhile and closes it",
          took is not None and took.ref == "still_hard"
          and inbox.pending("prove", "proved_meanwhile") is None
          and "settled elsewhere" in [x for x in inbox.items(("done",))
                                      if x.ref == "proved_meanwhile"][0].note)

    print("8. what even Claude Code could not do: reported, and retried")
    for it in inbox.items():
        inbox.close(it, "done", "cleared for this test")
    t0 = time.time()
    lines, summary = ib.unsolved_report(store, cfg, t0)
    check("nothing returned today: said so", "returned 0 item(s)" in summary and "None." in lines)
    parked = store.add_node(name="parked_one", kind="theorem", topic="graphs",
                            statement="theorem parked_one : True", status="stuck").id
    store.update(parked, meta={"parked": True, "parked_at": time.time() - 20 * 86400,
                               "open_problem": True, "decompositions": 3,
                               "handed_up": 1.0})
    item = inbox.add("prove", "parked_two", why="out of reach", tried="induction")
    inbox.close(item, "returned", "true but beyond me: needs a lemma on spans")
    fresh = store.add_node(name="parked_two", kind="theorem", topic="graphs",
                           statement="theorem parked_two : True", status="stuck").id
    store.update(fresh, meta={"parked": True, "parked_at": time.time() - 3 * 86400})
    hard = ops.add(title="Hard", statement="s " * 20, origin="stated", topic="graphs",
                   tractability=4, interest=4)
    ops.update_meta(hard.id, unformalizable=True)
    store.conn.execute("UPDATE open_problems SET updated_at=? WHERE id=?",
                       (time.time() - 30 * 86400, hard.id))
    store.conn.commit()
    lines, summary = ib.unsolved_report(store, cfg, t0)
    check("a returned item is reported with Claude Code's note",
          "returned 1 item(s)" in summary and any("needs a lemma on spans" in l for l in lines),
          summary)
    cfg.retry_days, cfg.retry_per_day = 14, 1
    sent = ib.retry_unsolved(store, cfg)
    check("one a day, the most valuable first", len(sent) == 1, str(sent))
    sent += ib.retry_unsolved(store, cfg)
    check("then the next; not one parked only 3 days ago",
          sorted(sent) == sorted(["parked_one", hard.ref]), str(sent))
    m = store.get(parked)
    check("a parked statement is back in the prove queue, with its budget renewed",
          m.status == "stated" and not m.meta.get("parked") and m.meta.get("decompositions") == 0
          and m.meta.get("retried") == 1
          and "parked_one" in {n.name for n in store.ready_to_prove()}, str(m.meta))
    h = ops.get(hard.id)
    check("an entry is back in the formalize queue",
          not h.meta.get("unformalizable") and h.meta.get("formalize_tries") == 0
          and hard.ref in {p.ref for p in ops.formalize_targets(10)})
    check("not again before retry_days", ib.retry_unsolved(store, cfg) == [])
    check("and the retries are reported", "2 went back to the agents" in
          ib.unsolved_report(store, cfg, t0)[1])
    cfg.retry_days = 0
    store.update(parked, meta=dict(store.get(parked).meta, parked=True, retried_at=0,
                                   parked_at=time.time() - 40 * 86400), status="stuck")
    check("retry_days 0: never", ib.retry_unsolved(store, cfg) == [])
    cfg.retry_days = 14
    returned = inbox.add("state", "OP-77", why="x")
    inbox.close(returned, "returned", "needs a definition Mathlib lacks")
    check("returned once, an entry is not handed up again",
          inbox.returned("state", "OP-77") and not inbox.returned("state", "OP-78"))
    mem = Memory(cfg, store)
    check("the agents' Prover, retrying, sees why Claude Code returned it",
          "false for n = 4" in mem.history_text(store.by_name("hard_one")))
    check("and the Proposer, stating an entry again, sees Claude Code's note",
          "Mathlib lacks" in mem.entry_history("OP-77"))

    print("9. settled items closed")
    n = store.add_node(name="settled_lemma", kind="theorem", topic="graph_theory",
                       statement="theorem settled_lemma : True", informal="x", status="stated")
    inbox.add("prove", "settled_lemma", why="handed up")
    store.update(n.id, status="proved")
    closed = inbox.close_settled()
    check("a statement proved meanwhile is closed", [x.ref for x in closed] == ["settled_lemma"]
          and inbox.pending("prove", "settled_lemma") is None)

    print("10. Codex's model: the stuck one only for a stuck proof")
    cfg2 = Config()
    cfg2.db_path = tmp / "kb2.sqlite3"
    cfg2.codex_model, cfg2.codex_stuck_model, cfg2.codex_deep_sessions = "sol", "astra", 3
    store2 = Store(cfg2.db_path)
    box = ib.Inbox(store2)
    check("nothing waiting: the usual model", ib.codex_model(store2, cfg2) == "sol")
    m = store2.add_node(name="main_open", kind="theorem", topic="graphs",
                        statement="theorem main_open : True", informal="x", status="stated")
    box.add("deep", "main_open", why="campaign", meta={"campaign": True, "session": 1})
    check("a campaign's early session: the usual model", ib.codex_model(store2, cfg2) == "sol")
    check("peek leaves it open", box.pending("deep", "main_open").status == "open")
    store2.update(m.id, status="stuck")
    check("a campaign goal the proving lane parked: still the usual model",
          ib.codex_model(store2, cfg2) == "sol")
    store2.update(m.id, status="stated")
    store2.conn.execute("UPDATE inbox SET meta=? WHERE ref='main_open'",
                        ('{"campaign": true, "session": 3}',))
    store2.conn.commit()
    check("a campaign item is never a stuck proof: campaign_fill decides whether it runs",
          ib.codex_model(store2, cfg2) == "sol")
    cfg2.codex_stuck_model = ""
    check("no stuck model set: the usual model", ib.codex_model(store2, cfg2) == "sol")
    cfg2.codex_campaign_model = "astra2"
    check("a campaign's item: the campaign model", ib.codex_model(store2, cfg2) == "astra2")
    cfg2.codex_give_up_stuck = True
    check("the campaign model even when stuck proofs are given up",
          ib.codex_model(store2, cfg2) == "astra2")
    cfg2.codex_campaign_model, cfg2.codex_give_up_stuck = "", False

    print("11. Codex gives up a stuck proof (codex_give_up_stuck)")
    cfg2.codex_stuck_model, cfg2.codex_give_up_stuck = "astra", True
    check("giving up: never the stuck model", ib.codex_model(store2, cfg2) == "sol")
    check("a campaign item queued is handed to Codex, whatever its session",
          (x := box.next(by="Codex", agent="codex", cfg=cfg2)) is not None and x.ref == "main_open")
    box.close(x, "returned", "Bottleneck: unchanged")
    store2.add_node(name="stuck_lemma", kind="theorem", topic="graphs",
                    statement="theorem stuck_lemma : True", informal="x", status="stuck")
    box.add("prove", "stuck_lemma", why="handed up")
    check("a stuck prove item: Codex skips it", box.next(by="Codex", agent="codex", cfg=cfg2) is None)
    check("and Claude Code still takes it",
          (x := box.next(by="Claude Code", cfg=cfg2)) is not None and x.ref == "stuck_lemma")
    box.close(x, "returned", "")
    store2.add_node(name="parked_goal", kind="theorem", topic="graphs",
                    statement="theorem parked_goal : True", informal="x", status="stuck")
    box.add("deep", "parked_goal", why="campaign", meta={"campaign": True, "session": 1})
    check("a campaign goal parked as stuck, early in its sessions: Codex works it",
          (x := box.next(by="Codex", agent="codex", cfg=cfg2)) is not None
          and x.ref == "parked_goal")
    cfg2.codex_campaign = ["main_open"]
    for _ in range(3):
        box.add("deep", "main_open", why="old", meta={"campaign": True})
        store2.conn.execute("UPDATE inbox SET status='returned', taken_at=1 WHERE ref='main_open'")
        store2.conn.commit()
    from aftd.kb.campaign import bottleneck_mark
    check("bottleneck marks are read from the notes",
          [bottleneck_mark(x) for x in ("Bottleneck: moved -- reduced to n<=9",
                                        "**Bottleneck:** unchanged", "no mark")]
          == ["moved", "unchanged", ""])
    store2.conn.execute("UPDATE inbox SET closed_at=2 WHERE ref='main_open'")
    store2.conn.execute("UPDATE inbox SET note='Bottleneck: moved -- x', closed_at=3 WHERE ref='main_open' "
                        "AND id=(SELECT max(id) FROM inbox WHERE ref='main_open')")
    store2.conn.commit()
    check("past its sessions but the bottleneck moved last time: filled again",
          ib.campaign_fill(store2, cfg2, box) == ["main_open"])
    store2.conn.execute("DELETE FROM inbox WHERE ref='main_open' AND status='open'")
    store2.conn.execute("UPDATE inbox SET note='Bottleneck: unchanged', closed_at=2 "
                        "WHERE ref='main_open'")
    store2.conn.commit()
    check("two sessions in a row unchanged: one harvest session is queued",
          ib.campaign_fill(store2, cfg2, box) == ["main_open"]
          and (h := box.pending("deep", "main_open")) is not None and h.meta.get("harvest")
          and "last session" in h.why)
    box.next(by="Codex", agent="codex", cfg=cfg2)
    box.close(box.get(h.id), "returned", "finished two lemmas")
    check("harvested: the campaign is not filled again",
          ib.campaign_fill(store2, cfg2, box) == [])
    cfg2.codex_give_up_stuck = False
    check("stuck proofs worked again (give_up_stuck off): a harvested campaign stays ended",
          ib.campaign_fill(store2, cfg2, box) == [])

    print("12. a statement goes back only after a try; stats per model")
    import os
    from aftd import cli
    os.environ["AFTD_AGENT"], os.environ["AFTD_MODEL"] = "codex", "terra"
    cfg2.root = tmp
    store2.add_node(name="try_me", kind="theorem", topic="graphs",
                    statement="theorem try_me : True", informal="x", status="stated")
    box.add("prove", "try_me", why="handed up")
    t = box.next(by="Codex", agent="codex", cfg=cfg2)

    def run2(action, ident, note=""):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = cli.cmd_inbox(types.SimpleNamespace(action=action, ident=ident, note=note,
                                                     urgent=False, by="x", verbose=False,
                                                     days=7), cfg2)
        return rc, out.getvalue()
    rc, out = run2("return", t.tag, "looks hard")
    check("nothing tried: return refused", rc == 1 and "nothing tried" in out, out)
    store2.conn.execute("INSERT INTO attempts (ts, agent, kind, outcome) VALUES (?,?,?,?)",
                        (time.time(), "operator:codex", "experiment", "ok"))
    store2.conn.commit()
    rc, out = run2("return", t.tag, "n <= 9 checked; general case open")
    check("after a computation: returned", rc == 0, out)
    rows = ib.stats(store2, 0)
    r = [x for x in rows if x["model"] == "terra" and x["kind"] == t.kind]
    check("stats count it under its model, as tried",
          len(r) == 1 and r[0]["returned"] == 1 and r[0]["untried"] == 0, str(rows))
    rc, out = run2("stats", "")
    check("the stats table prints", rc == 0 and "terra" in out, out)
    del os.environ["AFTD_AGENT"], os.environ["AFTD_MODEL"]

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


def test_concurrent_handoffs_share_one_item(tmp_path, monkeypatch):
    path = tmp_path / "kb.sqlite3"
    store = Store(path)
    inbox = ib.Inbox(store)
    other = ib.Inbox(Store(path))
    tx = store.tx

    # A second session wins the write just before the first starts its transaction.
    def interleave():
        monkeypatch.setattr(store, "tx", tx)
        other.add("deep", "campaign", why="first writer")
        return tx()

    monkeypatch.setattr(store, "tx", interleave)
    item = inbox.add("deep", "campaign", why="second writer")
    assert item.why == "first writer"
    assert [it.id for it in inbox.items()] == [item.id]
    assert store.conn.execute("SELECT COUNT(*) FROM events WHERE kind='handed_up'").fetchone()[0] == 1
    inbox.close(item, "returned", "try again")
    assert other.add("deep", "campaign", why="next session").id != item.id


def test_released_item_waits_for_another_session(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    inbox = ib.Inbox(store)
    monkeypatch.setenv("AFTD_SESSION_TAG", "first-session")
    first = inbox.add("deep", "campaign", why="campaign", meta={"campaign": True})
    other = inbox.add("pose", "pose", why="other work")
    assert inbox.next(by="codex", agent="codex").id == first.id
    inbox.reopen(inbox.get(first.id), "out of time")
    assert inbox.get(first.id).meta["campaign"] is True
    assert inbox.peek(agent="codex").id == other.id
    assert inbox.next(by="codex", agent="codex").id == other.id
    assert inbox.next(by="codex", agent="codex") is None

    # Even while the first session is running, another can take the item.
    monkeypatch.setenv("AFTD_SESSION_TAG", "second-session")
    assert inbox.next(by="codex", agent="codex").id == first.id
    inbox.reopen(inbox.get(first.id), "put back again")
    assert inbox.next(by="codex", agent="codex") is None
    # Releasing from another live session must not erase the first session's
    # exclusion, or the two sessions can hand the item back and forth.
    monkeypatch.setenv("AFTD_SESSION_TAG", "first-session")
    assert inbox.next(by="codex", agent="codex") is None
    monkeypatch.setenv("AFTD_SESSION_TAG", "third-session")
    assert inbox.peek(agent="codex").id == first.id
    monkeypatch.delenv("AFTD_SESSION_TAG")
    assert inbox.next(by="codex", agent="codex").id == first.id


def test_returned_campaign_waits_for_another_session(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    inbox = ib.Inbox(store)
    monkeypatch.setenv("AFTD_SESSION_TAG", "first-session")
    first = inbox.add("deep", "campaign", why="campaign", meta={"campaign": True})
    assert inbox.next(by="Codex", agent="codex").id == first.id
    inbox.close(inbox.get(first.id), "returned", "Bottleneck: moved -- a new route")

    # Refilling leaves the campaign available to other sessions while this
    # one proceeds to its remaining inbox work.
    followup = inbox.add("deep", "campaign", why="next session", meta={"campaign": True})
    other = inbox.add("pose", "pose", why="other work")
    assert inbox.next(by="Codex", agent="codex").id == other.id
    assert inbox.next(by="Codex", agent="codex") is None
    assert inbox.get(followup.id).status == "open"

    monkeypatch.setenv("AFTD_SESSION_TAG", "second-session")
    assert inbox.next(by="Codex", agent="codex").id == followup.id


def test_release_left_puts_back_only_its_own_session(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    inbox = ib.Inbox(store)
    a = inbox.add("deep", "a", why="a")
    b = inbox.add("deep", "b", why="b")
    c = inbox.add("deep", "c", why="c")
    monkeypatch.setenv("AFTD_SESSION_TAG", "s1")
    assert inbox.next(by="Codex", agent="codex").id == a.id
    monkeypatch.setenv("AFTD_SESSION_TAG", "s2")
    assert inbox.next(by="Codex", agent="codex").id == b.id
    monkeypatch.delenv("AFTD_SESSION_TAG")
    assert inbox.next(by="Codex", agent="codex").id == c.id  # no tag: anyone's
    # Session s1 ends: its item and the untagged one go back, s2's stays taken.
    assert sorted(inbox.release_left("Codex", 0, "s1")) == sorted([f"IN-{a.id}", f"IN-{c.id}"])
    assert inbox.get(b.id).status == "taken"
    assert inbox.release_left("Codex", 0, "s2") == [f"IN-{b.id}"]
    # A campaign item keeps its session count when taken.
    d = inbox.add("deep", "d", why="d", meta={"campaign": True, "session": 4})
    monkeypatch.setenv("AFTD_SESSION_TAG", "s3")
    assert inbox.next(by="Codex", agent="codex").id in (a.id, b.id, c.id, d.id)
    assert inbox.get(d.id).meta["session"] == 4


def test_session_lease_outlasts_deep_work_and_still_expires(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    inbox = ib.Inbox(store)
    now = [time.time()]
    monkeypatch.setattr(ib.time, "time", lambda: now[0])
    monkeypatch.setenv("AFTD_SESSION_TAG", "long-session")
    end = int(now[0] + 10 * 3600)
    monkeypatch.setenv("AFTD_SESSION_END", str(end))
    item = inbox.add("deep", "long-proof", why="needs time")
    taken = inbox.next(by="Codex", agent="codex")
    assert taken.id == item.id
    assert taken.meta["lease_until"] == end + ib.SESSION_LEASE_GRACE

    now[0] += 6 * 3600 + 1
    assert next(x for x in inbox.items() if x.id == item.id).status == "taken"
    now[0] = end + ib.SESSION_LEASE_GRACE + 1
    assert next(x for x in inbox.items() if x.id == item.id).status == "open"

    # A later claim must not inherit an expired session's extended lease.
    monkeypatch.setenv("AFTD_SESSION_END", "invalid")
    taken = inbox.next(by="Codex", agent="codex")
    assert "lease_until" not in taken.meta
    now[0] += 6 * 3600 + 1
    assert next(x for x in inbox.items() if x.id == item.id).status == "open"


def test_inbox_actions_do_not_close_another_sessions_claim(tmp_path, monkeypatch, capsys):
    from aftd import cli

    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    inbox = ib.Inbox(Store(cfg.db_path))
    item = inbox.add("deep", "claimed-proof", why="needs time")
    monkeypatch.setenv("AFTD_SESSION_TAG", "holder")
    assert inbox.next(by="Codex", agent="codex").id == item.id
    monkeypatch.setenv("AFTD_SESSION_TAG", "other")
    for action in ("done", "return", "thread", "release"):
        args = types.SimpleNamespace(action=action, ident=item.tag, note="RT-1: worked")
        assert cli.cmd_inbox(args, cfg) == 1
        assert "held by another session" in capsys.readouterr().out
        assert inbox.get(item.id).status == "taken"


def test_long_campaigns_take_turns_in_one_slot(tmp_path, monkeypatch):
    from aftd.kb import campaign

    cfg = Config()
    cfg.root = tmp_path
    cfg.codex_campaign = ["old_a", "old_b", "fresh"]
    cfg.campaign_slots, cfg.campaign_autopick, cfg.campaign_autostart = 3, True, False
    cfg.campaign_long_sessions, cfg.campaign_long_slots = 2, 1
    monkeypatch.delenv("AFTD_SESSION_TAG", raising=False)
    store = Store(tmp_path / "kb.sqlite3")
    for name in cfg.codex_campaign:
        store.add_node(name=name, kind="theorem", topic="graph_theory", informal=name,
                       statement=f"theorem {name} : True", status="stated")
    inbox = ib.Inbox(store)

    def session(name):
        it = inbox.add("deep", name, why="x", meta={"campaign": True})
        with store.tx() as c:
            c.execute("UPDATE inbox SET taken_at=? WHERE id=?", (time.time(), it.id))
        inbox.close(inbox.get(it.id), "returned", "Bottleneck: moved")

    session("old_a"), session("old_b")
    assert campaign.paused(store, cfg) == set(), "one session: not long yet"
    session("old_a"), session("old_b")
    assert campaign.paused(store, cfg) == {"old_b"}
    assert [c.name for c in campaign.worked(store, cfg)] == ["old_a", "fresh"]
    assert "2 of 3" in campaign.pick_due(store, cfg), "the slot freed is for a new goal"
    assert "paused" in campaign.report(store, cfg)
    assert ib.campaign_fill(store, cfg, inbox) == ["old_a", "fresh"]

    # An item queued before its campaign was paused stays, and nobody takes it.
    waiting = inbox.add("deep", "old_b", why="x", meta={"campaign": True})
    took = [inbox.next(by="Codex", agent="codex", cfg=cfg) for _ in range(3)]
    assert {t.ref for t in took if t} == {"old_a", "fresh"} and took[-1] is None
    assert ib.session_due(inbox, cfg, agent="codex") == ""
    assert campaign.paused(store, cfg) == {"old_b"}, "the one at work goes on"

    # Its session ended, the other one has the fewest: they take turns.
    inbox.close(inbox.get(next(t.id for t in took if t and t.ref == "old_a")), "returned",
                "Bottleneck: moved")
    assert campaign.paused(store, cfg) == {"old_a"}
    assert inbox.next(by="Codex", agent="codex", cfg=cfg).id == waiting.id
    cfg.campaign_long_sessions = 0
    assert campaign.paused(store, cfg) == set()


def test_kept_campaign_never_stalls_or_waits(tmp_path, monkeypatch):
    from aftd.kb import campaign

    cfg = Config()
    cfg.root = tmp_path
    cfg.codex_campaign = ["kept", "other"]
    cfg.codex_deep_sessions, cfg.campaign_stall_sessions = 2, 2
    cfg.campaign_max_sessions = 3
    monkeypatch.delenv("AFTD_SESSION_TAG", raising=False)
    store = Store(tmp_path / "kb.sqlite3")
    for name in cfg.codex_campaign:
        store.add_node(name=name, kind="theorem", topic="graph_theory", informal=name,
                       statement=f"theorem {name} : True", status="stated")
    inbox = ib.Inbox(store)
    for name in cfg.codex_campaign * 3:
        it = inbox.add("deep", name, why="x", meta={"campaign": True})
        with store.tx() as c:
            c.execute("UPDATE inbox SET taken_at=? WHERE id=?", (time.time(), it.id))
        inbox.close(inbox.get(it.id), "returned", "Bottleneck: unchanged")
    kept, other = campaign.campaigns(store, cfg)
    assert campaign.harvest_due(kept, cfg) and campaign.harvest_due(other, cfg)

    cfg.campaign_keep = ["kept"]
    assert not campaign.stalled(kept, cfg) and not campaign.given_up(kept, cfg)
    assert campaign.harvest_due(other, cfg)
    cfg.campaign_long_sessions, cfg.campaign_long_slots = 1, 0
    assert "kept" not in campaign.paused(store, cfg)
    ib.campaign_fill(store, cfg, inbox)
    item = inbox.pending("deep", "kept")
    assert item.urgent and not item.meta.get("harvest"), "its next session, first in the queue"
    assert inbox.pending("deep", "other").meta.get("harvest")


def test_assigned_item_is_one_agents_alone(tmp_path, capsys):
    from aftd import cli

    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    inbox = ib.Inbox(Store(cfg.db_path))
    item = inbox.add("prove", "codes", why="refused")
    args = lambda **k: types.SimpleNamespace(**{"action": "assign", "ident": item.tag,
                                                "note": "", "agent": "codex", **k})
    assert cli.cmd_inbox(args(), cfg) == 0
    assert inbox.next(by="Claude Code", agent="claude") is None
    assert inbox.next(by="Codex", agent="codex").id == item.id
    assert inbox.release_left("Codex", 0) == [item.tag]
    assert inbox.peek(agent="claude") is None, "put back, it is still Codex's"
    assert cli.cmd_inbox(args(agent="claude"), cfg) == 0
    assert inbox.peek(agent="claude").id == item.id
    deep = inbox.add("deep", "d", why="x")
    assert cli.cmd_inbox(args(ident=deep.tag, agent="claude"), cfg) == 1
    capsys.readouterr()


def test_claude_code_only_checks(tmp_path, monkeypatch, capsys):
    from aftd import cli
    from aftd.agents import blog

    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    cfg.cc_agents, cfg.claude_checks_only = ["claude", "codex"], True
    store = Store(cfg.db_path)
    inbox = ib.Inbox(store)
    inbox.add("prove", "p", why="x")
    review = inbox.add("review_post", "post", why="x", urgent=True)
    assert inbox.peek(agent="claude", cfg=cfg) is None
    assert ib.session_due(inbox, cfg, agent="claude") == ""
    failed = inbox.add("publish", "publish-d", why="x", urgent=True)
    assert inbox.peek(agent="claude", cfg=cfg).id == failed.id, "Codex may not publish"
    inbox.close(failed, "done", "x")

    # Codex rates it top: not approved, handed to Claude Code.
    post = types.SimpleNamespace(slug="post", title="T", status="draft", tier="medium", tier_why="",
                                 tweet="")
    monkeypatch.setattr(blog, "load", lambda c, s: post)
    monkeypatch.setattr(blog, "approve", lambda *a, **k: (_ for _ in ()).throw(ValueError("reached")))
    args = types.SimpleNamespace(action="approve", slug="post", tier="top", tier_why="settles it",
                                 by="Codex", why="")
    monkeypatch.setenv("AFTD_AGENT", "codex")
    assert inbox.next(by="Codex", agent="codex", cfg=cfg).id == review.id
    assert cli.cmd_blog(args, cfg) == 0
    it = inbox.get(review.id)
    assert it.status == "open" and it.meta["only"] == "claude" and "settles it" in it.tried
    assert inbox.peek(agent="codex", cfg=cfg).kind == "prove"
    assert "urgent" in ib.session_due(inbox, cfg, agent="claude")
    assert inbox.next(by="Claude Code", agent="claude", cfg=cfg).id == review.id
    # Claude Code's own approval, and Codex's of a lower tier, go through.
    # A top one needs its tweet.
    monkeypatch.setenv("AFTD_AGENT", "claude")
    assert cli.cmd_blog(args, cfg) == 1 and "needs its tweet" in capsys.readouterr().out
    args.tweet = "All n are settled."
    assert cli.cmd_blog(args, cfg) == 1 and "reached" in capsys.readouterr().out
    monkeypatch.setenv("AFTD_AGENT", "codex")
    args.tier = "medium"
    assert cli.cmd_blog(args, cfg) == 1 and "reached" in capsys.readouterr().out


def test_claude_code_reviews_what_codex_does_not_get_to(tmp_path):
    cfg = Config()
    cfg.db_path, cfg.log_dir = tmp_path / "kb.sqlite3", tmp_path
    cfg.claude_checks_only = True
    store = Store(cfg.db_path)
    inbox = ib.Inbox(store)
    inbox.add("prove", "p", why="x")
    post = inbox.add("review_post", "post", why="x", urgent=True)
    due = lambda: ib.session_due(inbox, cfg, agent="claude")  # noqa: E731
    assert due() == ""
    mark = tmp_path / ".inbox-cc.limited.codex"
    mark.touch()
    assert "urgent" in due() and inbox.peek(agent="claude", cfg=cfg).id == post.id
    old = time.time() - 2 * 3600
    os.utime(mark, (old, old))
    assert due() == "", "the limit is over"
    with store.tx() as c:
        c.execute("UPDATE inbox SET created_at=? WHERE id=?", (old, post.id))
    assert "urgent" in due(), "two hours unreviewed, whatever the reason"
    assert inbox.next(by="Claude Code", agent="claude", cfg=cfg).id == post.id
    assert inbox.peek(agent="claude", cfg=cfg) is None, "the rest stays Codex's"


def test_claude_code_stands_in_for_codex(tmp_path):
    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    cfg.cc_agents, cfg.cc_parallel = ["claude", "claude"], 2
    cfg.claude_checks_only, cfg.codex_deep_parallel, cfg.cc_hours = True, 3, "03:00-03:01"
    inbox = ib.Inbox(Store(cfg.db_path))
    noon = time.mktime((2026, 12, 25, 12, 0, 0, 0, 0, -1))
    due = lambda busy: ib.session_due(inbox, cfg, noon, busy=busy, agent="claude")  # noqa: E731
    for r in ("d1", "d2"):
        inbox.add("deep", r, why="x", urgent=True)
    inbox.add("prove", "p", why="x")
    assert due(0) == "" and inbox.peek(agent="claude", cfg=cfg) is None
    cfg.claude_deep = True
    assert "urgent" in due(0) and "urgent" in due(1) and due(2) == ""
    inbox.add("review_post", "post", why="x", urgent=True)
    # What the release waits for first, then the deep items, then the rest.
    kinds = [inbox.next(by="Claude Code", agent="claude", cfg=cfg).kind for _ in range(4)]
    assert kinds == ["review_post", "deep", "deep", "prove"]


def test_other_items_get_a_turn_behind_the_deep_queue(tmp_path):
    cfg = Config()
    cfg.db_path = tmp_path / "kb.sqlite3"
    cfg.codex_deep_parallel = 2
    inbox = ib.Inbox(Store(cfg.db_path))
    for r in ("d1", "d2", "d3"):
        inbox.add("deep", r, why="x")
    inbox.add("prove", "p", why="x")
    kinds = [inbox.next(by="Codex", agent="codex", cfg=cfg).kind for _ in range(4)]
    assert kinds == ["deep", "deep", "prove", "deep"]


if __name__ == "__main__":
    sys.exit(main())
