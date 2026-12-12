"""Codex's deep queue (kb/inbox.py `deep_fill`, kind `deep`): the parked main
statements of open problems are kept waiting for Codex alone, before its other
items, a few at a time, each a bounded number of sessions apart. No Lean and
no API key needed.

Run with `python3 tests/test_deep.py`.
"""

from __future__ import annotations

import sys
import tempfile
import time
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


def node(store, name, status="stuck", **meta):
    return store.add_node(name=name, kind="theorem", topic="graph_theory",
                          statement=f"theorem {name} : True", informal=f"{name} holds.",
                          status=status, meta=meta)


def work_all(inbox, note: str) -> None:
    """Codex takes every deep item waiting and returns it."""
    while (it := inbox.next(by="Codex", agent="codex")) is not None:
        inbox.close(it, "returned", note)


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-deep-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.cc_agents = ["claude", "codex"]
    cfg.codex_deep_open, cfg.codex_deep_sessions, cfg.codex_deep_retry_days = 2, 2, 3.0
    store = Store(cfg.db_path)
    inbox = ib.Inbox(store)

    for name in ("conj_a", "conj_b", "conj_c"):
        node(store, name, parked=True, open_problem_role="statement", open_problem="OP-1")
    node(store, "parked_lemma", parked=True)                      # no open problem's role
    node(store, "open_negation", parked=True, open_problem_role="negation")
    node(store, "being_proved", status="stated", open_problem_role="statement")

    print("1. filling")
    added = ib.deep_fill(store, cfg)
    check("two, the cap", len(added) == 2 and set(added) <= {"conj_a", "conj_b", "conj_c"}, str(added))
    check("full: nothing more", ib.deep_fill(store, cfg) == [])
    cfg2 = Config()
    cfg2.cc_agents = ["claude"]
    check("without Codex, none", ib.deep_fill(store, cfg2) == [])

    print("2. Codex's alone, and first")
    inbox.add("prove", "plain_lemma", why="handed up", priority=99)
    inbox.add("review_post", "a-post", why="new result", urgent=True)
    first = inbox.next(by="Claude Code", agent="claude")
    check("Claude Code takes the urgent review", first.kind == "review_post")
    second = inbox.next(by="Claude Code", agent="claude")
    check("then the prove item, never a deep one", second.kind == "prove")
    check("nothing more for Claude Code", inbox.next(by="Claude Code", agent="claude") is None)
    deep = inbox.next(by="Codex", agent="codex")
    check("Codex takes a deep item", deep is not None and deep.kind == "deep")
    check("Codex is due for a deep item at any hour", "urgent" in ib.session_due(
        inbox, cfg, busy=0, agent="codex"))
    check("Claude Code is not, for one", ib.session_due(inbox, cfg, busy=0, agent="claude") == "")

    print("3. sessions, apart")
    inbox.close(deep, "returned", "route X stops at the n=5 case")
    added = ib.deep_fill(store, cfg)
    check("the returned one does not come back at once",
          deep.ref not in added and len(added) == 1, str(added))
    later = time.time() + 4 * 86400
    work_all(inbox, "no luck")
    again = ib.deep_fill(store, cfg, now=later)
    check("after the retry days, it is back", deep.ref in again, str(again))
    work_all(inbox, "no luck again")
    check("after its last session, never again",
          deep.ref not in ib.deep_fill(store, cfg, now=later + 8 * 86400))
    untaken = inbox.add("deep", "conj_d_never_taken", why="x")
    inbox.close(untaken, "returned", "withdrawn before any session")
    node(store, "conj_d_never_taken", parked=True, open_problem_role="statement")
    work_all(inbox, "room for it")
    check("an item no session took counts for nothing",
          "conj_d_never_taken" in ib.deep_fill(store, cfg, now=later + 8 * 86400))

    print("4. ranked by value times tractability")
    from aftd.kb.open_problems import OpenProblems
    store2 = Store(tmp / "kb2.sqlite3")
    ops2 = OpenProblems(store2)
    h2 = ops2.add(title="Hard", statement="s " * 20, origin="stated", topic="graphs",
                  tractability=1, interest=5)
    e2 = ops2.add(title="Easy", statement="s " * 20, origin="stated", topic="graphs",
                  tractability=4, interest=5)
    node(store2, "aaa_hard", parked=True, open_problem_role="statement", open_problem_id=h2.id)
    node(store2, "zzz_easy", parked=True, open_problem_role="statement", open_problem_id=e2.id)
    cfg.codex_deep_open = 1
    check("the tractable one first", ib.deep_fill(store2, cfg) == ["zzz_easy"])
    store.update(store.by_name("conj_c").id, status="proved")
    check("a proved one is settled", ib.resolution(store, "deep", "conj_c") == "proved")

    print("5. refuted statements do not get deep sessions")
    store3 = Store(tmp / "kb3.sqlite3")
    stale = node(store3, "refuted_guess", parked=True, open_problem_role="statement",
                 disproved_by="not_refuted_guess")
    node(store3, "not_refuted_guess", status="proved")
    node(store3, "unverified_guess", parked=True, open_problem_role="statement",
         disproved_by="unverified_negation")
    node(store3, "unverified_negation", status="stated")
    node(store3, "open_guess", parked=True, open_problem_role="statement")
    check("a proved refutation settles both proof queues",
          all(ib.resolution(store3, kind, stale.name) == "refuted by not_refuted_guess"
              for kind in ("prove", "deep")))
    check("an unproved refutation does not settle its target",
          ib.resolution(store3, "deep", "unverified_guess") == "")
    cfg.codex_deep_open = 2
    added = ib.deep_fill(store3, cfg)
    check("fill skips the refuted target and keeps open work",
          set(added) == {"unverified_guess", "open_guess"}, str(added))
    inbox3 = ib.Inbox(store3)
    old = inbox3.add("deep", stale.name, why="queued before refutation", urgent=True)
    next_item = inbox3.next(by="Codex", agent="codex")
    check("next closes a stale refuted item instead of taking it",
          next_item is not None and next_item.ref != stale.name
          and inbox3.get(old.id).status == "done")
    store3.update(stale.id, meta={**stale.meta, "parked_at": time.time() - 10 * 86400})
    cfg.retry_days, cfg.retry_per_day = 1, 2
    check("the agents' retry queue also skips the refuted target",
          ib.retry_unsolved(store3, cfg) == [])

    print("6. a campaign stays queued, first and outside the limits")
    store4 = Store(tmp / "kb4.sqlite3")
    node(store4, "big_conj", status="stated", thread="RT-1")   # not parked: still queued
    node(store4, "small_conj", parked=True, open_problem_role="statement")
    cfg.codex_deep_open, cfg.codex_deep_sessions = 1, 1
    cfg.codex_campaign = ["big_conj", "no_such_statement"]
    added = ib.deep_fill(store4, cfg)
    check("the campaign's statement and the usual deep item, beside it",
          set(added) == {"big_conj", "small_conj"}, str(added))
    inbox4 = ib.Inbox(store4)
    it = inbox4.next(by="Codex", agent="codex")
    check("Codex takes the campaign first", it is not None and it.ref == "big_conj"
          and it.meta.get("campaign"), str(it and it.ref))
    for k in range(3):  # past codex_deep_sessions, with no retry delay
        inbox4.close(it, "returned", f"Bottleneck: moved -- session {k + 1}")
        ib.deep_fill(store4, cfg)
        it = inbox4.next(by="Codex", agent="codex")
    check("it comes back after every session, past the session limit",
          it is not None and it.ref == "big_conj" and "Session 4." in it.why, str(it and it.why))
    inbox4.close(it, "returned", "session 4")
    big = store4.by_name("big_conj")
    store4.update(big.id, status="proved")
    check("settled, it stops", "big_conj" not in ib.deep_fill(store4, cfg))

    print("7. campaigns take turns, each with its blueprint")
    from aftd import checks
    from aftd.kb import campaign
    store5 = Store(tmp / "kb5.sqlite3")
    cfg.root = tmp
    node(store5, "conj_a", status="stated")
    node(store5, "conj_b", status="stated")
    node(store5, "lemma_a1", status="proved")
    node(store5, "lemma_a2", status="stated")
    cfg.codex_campaign = ["conj_a", "conj_b"]
    cfg.codex_deep_sessions = 5  # not stalled yet: the stall comes below
    inbox5 = ib.Inbox(store5)
    taken = []
    for k in range(4):
        ib.deep_fill(store5, cfg)
        it = inbox5.next(by="Codex", agent="codex")
        taken.append(it.ref)
        inbox5.close(it, "returned", f"session {k + 1}")
    check("the one with fewer sessions goes first", taken == ["conj_a", "conj_b"] * 2, str(taken))
    ib.deep_fill(store5, cfg)
    it = [i for i in inbox5.items() if i.ref == "conj_a"][0]
    check("with no blueprint, the item asks for one",
          "state/campaigns/conj_a.md" in it.why and "write it first" in it.why, it.why)
    now = time.time()
    found = checks.check_campaigns(cfg, store5, now)
    check("no blueprint after a session is reported",
          any("conj_a has no blueprint" in f for f in found), str(found))
    bp = campaign.blueprint_path(cfg, "conj_a")
    bp.parent.mkdir(parents=True, exist_ok=True)
    bp.write_text("# Route\n- `conj_a` <- `lemma_a1` (proved), `lemma_a2` (agents), `not_a_node`\n")
    c = campaign.campaigns(store5, cfg)[0]
    check("the blueprint's lemmas are read from the knowledge base",
          c.lemmas == {"lemma_a1": "proved", "lemma_a2": "stated"} and c.sessions == 2, str(c))
    found = checks.check_campaigns(cfg, store5, now)
    check("a current blueprint is fine", not any("conj_a" in f for f in found), str(found))
    import os
    os.utime(bp, (now - 7200, now - 7200))
    store5.conn.execute("UPDATE inbox SET closed_at=? WHERE ref='conj_a' AND closed_at>0", (now - 60,))
    store5.conn.commit()
    found = checks.check_campaigns(cfg, store5, now)
    check("a session that left it stale is reported",
          any("conj_a: its last session" in f for f in found), str(found))
    cfg.codex_give_up_stuck, cfg.codex_deep_sessions = True, 2
    from aftd.kb.campaign import harvest_due
    check("two sessions with no bottleneck mark: harvest first, not given up yet",
          harvest_due(campaign.campaigns(store5, cfg)[0], cfg)
          and not any("conj_a given up" in f for f in checks.check_campaigns(cfg, store5, now)))
    cfg.campaign_harvest = False
    found = checks.check_campaigns(cfg, store5, now)
    check("a campaign given up is reported as such, not as a stale blueprint",
          any("conj_a given up after 2" in f for f in found)
          and not any("conj_a: its last session" in f for f in found), str(found))
    from aftd.kb.campaign import active, pick_due, postmortem_path, write_postmortems
    cfg.codex_give_up_stuck = False
    check("stuck proofs worked again (give_up_stuck off): a stalled campaign still ends",
          "conj_a" not in [c.name for c in active(store5, cfg)])
    cfg.codex_give_up_stuck = True
    cfg.campaign_autopick = True
    check("a campaign given up is not active", "conj_a" not in [c.name for c in active(store5, cfg)])
    node(store5, "not_conj_b", status="proved", refutes="conj_b")
    cb = store5.by_name("conj_b")
    store5.update(cb.id, status="stuck", meta={**cb.meta, "disproved_by": "not_conj_b"})
    check("a refuted campaign (stuck, disproved_by a proved node) is not active",
          "conj_b" not in [c.name for c in active(store5, cfg)])
    check("and the checks call it settled",
          any("conj_b is settled (refuted by not_conj_b)" in f
              for f in checks.check_campaigns(cfg, store5, now)))
    written = write_postmortems(store5, cfg)
    pm = postmortem_path(cfg, "conj_a")
    check("its post-mortem is written once, with its lemmas and last notes",
          pm in written and "lemma_a1" in pm.read_text() and "### " in pm.read_text()
          and not write_postmortems(store5, cfg),
          pm.read_text() if pm.exists() else "none")
    cfg.codex_campaign = ["conj_a"]
    check("nothing worked: a pick is due", pick_due(store5, cfg) != "")
    (pm.parent / "candidates-2026-11-02.md").write_text("# picks\n")
    check("not again within campaign_pick_days", pick_due(store5, cfg) == "")
    found = checks.check_campaigns(cfg, store5, now)
    check("the checks say the candidates wait for the operator",
          any("candidates-2026-11-02.md wait" in f for f in found), str(found))
    from aftd.kb.campaign import adopt, adoptable, blueprint_path
    from aftd.kb.screen import SPRINT_WORTH as sc_worth
    import json as _json
    cfg.campaign_autostart, cfg.campaign_slots = True, 2
    retired = store5.by_name("lemma_a2")
    store5.update(retired.id, status="rejected", last_error="Retired as an open problem: x")
    (pm.parent / "picks-2026-11-03.json").write_text(_json.dumps([
        {"rank": 2, "name": "lemma_a2", "title": "Second", "route": "use `lemma_a1`"},
        {"rank": 1, "name": "conj_a"}, {"rank": 3, "name": "not_there"}]))
    check("a pick tried before or not in the knowledge base is not started",
          [r["name"] for r in adoptable(store5, cfg)] == ["lemma_a2"], str(adoptable(store5, cfg)))
    check("a pick waits: no new pick session", pick_due(store5, cfg, now + 30 * 86400) == "")
    started = adopt(store5, cfg)
    goal = store5.by_name("lemma_a2")
    check("the pick starts by itself: on the slate, stated, an open problem, with a blueprint",
          started == ["lemma_a2"] and cfg.codex_campaign == ["conj_a", "lemma_a2"]
          and goal.status == "stated" and goal.meta.get("open_problem")
          and "use `lemma_a1`" in blueprint_path(cfg, "lemma_a2").read_text(),
          f"{started} {cfg.codex_campaign} {goal.status}")
    check("and has its deep item", "lemma_a2" in ib.deep_fill(store5, cfg) or
          ib.Inbox(store5).pending("deep", "lemma_a2") is not None)
    check("not started twice", adopt(store5, cfg) == [])
    sp = ib.Inbox(store5).add("deep", "lemma_a1", why="sprint", priority=sc_worth + 7,
                              meta={"sprint": True, "session": 0})
    camp = ib.Inbox(store5).pending("deep", "lemma_a2")
    check("a sprint ranks above a campaign's item",
          ib.worth(store5, sp) > ib.worth(store5, camp), f"{ib.worth(store5, sp)} {ib.worth(store5, camp)}")
    check("one slot still free and no pick left: a pick is due",
          pick_due(store5, cfg, now + 30 * 86400) != "")
    from aftd.kb import screen as sc
    from aftd.kb.open_problems import OpenProblems
    ops = OpenProblems(store5)
    hi = ops.add(title="Central one", statement="S", source="arXiv:1", topic="graphs",
                 interest=5, tractability=2, origin="stated")
    lo = ops.add(title="Side one", statement="S2", source="arXiv:2", topic="graphs",
                 interest=3, tractability=4, origin="stated")
    cfg.screen_min_interest, cfg.screen_promote, cfg.screen_sprint_sessions = 5, 7, 2
    check("the screen's pool: the most important open problems, not yet screened",
          [p.id for p in sc.pool(store5, cfg)] == [hi.id], str(sc.pool(store5, cfg)))
    ops.update_meta(hi.id, screen={"ok": True, "signal": "counterexample", "score": 9,
                                   "central": True, "summary": "K_7 fails", "next": "check"})
    check("screened: out of the pool", sc.pool(store5, cfg) == [])
    check("a hit with no statement is handed up to be stated, once",
          sc.promote(store5, cfg) == [hi.ref] and sc.promote(store5, cfg) == []
          and ib.Inbox(store5).pending("state", hi.ref).urgent)
    check("the report lists it", "counterexample, 9, central" in sc.report(store5, cfg))
    cfg.campaign_autostart = False
    cfg.codex_campaign = ["conj_a"]
    cfg.campaign_autopick = False
    cfg.codex_give_up_stuck, cfg.campaign_harvest = False, True
    check("the report names what is not proved",
          "not proved: lemma_a2" in campaign.report(store5, cfg, now))

    print("8. Lean, not the note, says whether a campaign session moved")
    store8 = Store(tmp / "kb8.sqlite3")
    cfg.codex_campaign = ["conj_m"]
    cfg.codex_deep_sessions, cfg.campaign_stall_sessions, cfg.campaign_harvest = 2, 2, True
    node(store8, "conj_m", status="stated")
    side = node(store8, "side_lemma", status="stated")
    step = node(store8, "step_b", status="stated")
    bp = campaign.blueprint_path(cfg, "conj_m")
    bp.write_text("# M\n\n## Route\n- `side_lemma`, `step_b`\n\n## Bottleneck\n"
                  "Lean: `step_b`, `not_a_node`\n\nThe step everything waits on.\n")
    check("the Lean: line names the bottleneck",
          campaign.bottleneck_snapshot(store8, cfg, "conj_m") == {"step_b": "stated"})
    inbox8 = ib.Inbox(store8)

    def session(note: str, prove=None) -> None:
        ib.campaign_fill(store8, cfg, inbox8)
        it = inbox8.next(by="Codex", agent="codex", cfg=cfg)
        assert it is not None and it.ref == "conj_m", it
        if prove is not None:
            store8.update(prove.id, status="proved")
            store8.log("kb", "node_proved", prove.id)
        inbox8.close(it, "returned", note)

    session("Bottleneck: moved -- proved the side lemma", prove=side)
    c = campaign.campaigns(store8, cfg)[0]
    snap = store8.conn.execute("SELECT json_extract(meta, '$.bottleneck_at_take') FROM inbox "
                               "WHERE ref='conj_m'").fetchone()[0]
    check("the session's snapshot is kept", snap == '{"step_b":"stated"}', str(snap))
    check("a lemma around the bottleneck proved, the note saying moved: unchanged",
          c.marks == ["unchanged"] and c.mark_sources == ["lean"], f"{c.marks} {c.mark_sources}")
    session("Bottleneck: unchanged", prove=step)
    c = campaign.campaigns(store8, cfg)[0]
    check("the bottleneck statement proved: moved, whatever the note says",
          c.marks == ["unchanged", "moved"], str(c.marks))
    bp.write_text("# M\n\n## Bottleneck\nNo Lean line here.\n")
    session("Bottleneck: moved -- a new idea")
    session("Bottleneck: moved -- another idea")
    c = campaign.campaigns(store8, cfg)[0]
    check("with no Lean: line, sessions are unchanged and the campaign stalls",
          c.marks[-2:] == ["unchanged", "unchanged"] and campaign.harvest_due(c, cfg),
          f"{c.marks} {campaign.stalled(c, cfg)!r}")
    check("the report says no bottleneck statement is named",
          "no `Lean:` statement named" in campaign.report(store8, cfg))

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
