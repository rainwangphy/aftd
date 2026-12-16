"""The status page counts the day as its News entry does (kb/day.py), and a
release pushed again after a failed push shows as done."""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.config import Config  # noqa: E402
from aftd.daily import Daily  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import day as kbday  # noqa: E402
from aftd.status import _frontier_track, _research_tiers, _runs  # noqa: E402

DAY = "2026-10-27"


def test_counts_as_the_news_entry() -> None:
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        tmp = Path(t)
        store = Store(tmp / "kb.sqlite3")
        store.upsert_topic("graphs", "tcs", "Graphs")

        def add(name, kind="theorem", origin="proposer", daily=True, proved=True, axioms="propext"):
            n = store.add_node(name=name, kind=kind, topic="graphs", origin=origin,
                               statement=f"theorem {name} : True", status="stated",
                               meta={"daily": DAY} if daily else {})
            if proved:
                store.update(n.id, status="proved", axioms=axioms)
            return n

        old = add("old_lemma", origin="manager", daily=False, proved=False)
        add("yesterdays", daily=False)
        store.conn.execute("UPDATE nodes SET created_at = created_at - 3600")
        store.conn.commit()
        seq0 = store.conn.execute("SELECT MAX(proved_seq) FROM nodes").fetchone()[0]
        t0 = time.time() - 1

        add("a")                                            # proved, stated
        add("b", proved=False)                              # stated
        add("d", kind="def")                                # beside: a definition
        store.update(old.id, status="proved", axioms="propext")  # beside: an earlier lemma
        add("e", origin="operator:codex")                   # proved, stated (tagged daily)
        add("s", axioms="propext, sorryAx")                 # stated; its proof is not trusted
        add("g", origin="operator:codex", daily=False)      # beside: another session's lemma

        got = kbday.counts(store, DAY, t0, seq0)
        assert got == {"stated": 4, "stated_other": 2, "proved": 2, "proved_other": 4}, got

        # ... which is what the day's entry reports.
        cfg = Config()
        cfg.root, cfg.db_path, cfg.log_dir = tmp, tmp / "kb.sqlite3", tmp / "logs"
        d = Daily(cfg, log=lambda m: None, day=DAY)
        d.store, d.t0, d.seq0, d.proven = store, t0, seq0, set()
        d.problems = type("P", (), {"all": lambda self: [], "papers": lambda self, n: []})()
        d.tally()
        assert sorted(d.report.proved) == ["a", "e"], d.report.proved
        assert len([n for n in d.todays() if n.kind == "theorem"]) == got["stated"]


def test_research_results_split_by_tier() -> None:
    """One per post, as the card's number counts them; a post at its highest tier."""
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        store = Store(Path(t) / "kb.sqlite3")
        store.upsert_topic("graphs", "tcs", "Graphs")
        t0 = time.time() - 60

        def add(name, post, tier, at=t0 + 1):
            meta = {"blog": post, "blog_approved": at}
            if tier:
                meta["tier"] = tier
            store.add_node(name=name, kind="theorem", topic="graphs", origin="proposer",
                           statement=f"theorem {name} : True", status="proved", meta=meta)

        add("a1", "p-a", "top")
        add("a2", "p-a", "top")        # same post: one result
        add("b", "p-b", "medium")
        add("c1", "p-c", "low")
        add("c2", "p-c", "medium")     # mixed tiers: counted at its highest
        add("d", "p-d", "low")
        add("e", "p-e", "")            # no tier yet: in the total, in no tier
        add("old", "p-old", "top", at=t0 - 3600)  # approved before the release
        assert _research_tiers(store.conn, t0) == {"top": 1, "medium": 2, "low": 1}


def runs_of(log: str) -> list[dict]:
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        cfg = Config()
        cfg.log_dir = Path(t)
        (cfg.log_dir / "daily.log").write_text(log)
        start = time.mktime(time.strptime(f"{DAY} 19:59:00", "%Y-%m-%d %H:%M:%S"))
        return _runs(cfg, start, start + 3600 * 3)


FAILED = """=== 2026-10-27 20:00:00 step publish
driver: publishing
daily: publish failed
publish: not committed -- the public CI would fail on this:
driver: step publish exited 1 at 2026-10-27 20:03:53
driver: step publish exited 0
=== 2026-10-27 20:03:53 step explain
"""


def test_the_days_first_publish_is_marked_at_its_time() -> None:
    assert [r["state"] for r in runs_of(FAILED)] == ["failed"]
    pts = lambda log: [(r["state"], bool(r.get("point")), time.strftime("%H:%M", time.localtime(r["start"])))  # noqa: E731
                       for r in runs_of(log)]
    hand = lambda t, ok: (f"=== 2026-10-27 {t} publish by hand (scripts/publish.py --push)\n"  # noqa: E731
                          f"daily: publish {'ok' if ok else 'failed'}\n")
    # The release stays failed at 20:00; the day's results first reached the
    # site at 21:44 -- marked there, and only there: the failed try before it
    # and the small publishes after it are not (the user, 2026-10-28).
    log = FAILED + hand("21:20:00", False) + hand("21:44:49", True) + hand("22:18:13", True)
    assert pts(log) == [("failed", False, "20:00"), ("done", True, "21:44")], pts(log)
    # Logged out of order (a line added later): the earliest publish counts.
    log = FAILED + hand("22:18:13", True) + hand("21:44:49", True)
    assert pts(log) == [("failed", False, "20:00"), ("done", True, "21:44")], pts(log)
    # The explanations' own publish went through: marked where that step ended.
    explain = ("=== 2026-10-27 20:03:53 step explain (daemon)\n=== 2026-10-27 20:03:53 step explain\n"
               "driver: explaining\ndaily: publish ok\n"
               "driver: step explain exited 0 at 2026-10-27 21:18:47\ndriver: step explain exited 0\n")
    log = FAILED.replace("=== 2026-10-27 20:03:53 step explain\n", "") + explain + hand("22:18:13", True)
    assert pts(log) == [("failed", False, "20:00"), ("done", True, "21:18")], pts(log)
    # The explanations' publish failed too: the first by hand is the mark.
    log = FAILED.replace("=== 2026-10-27 20:03:53 step explain\n", "") \
        + explain.replace("daily: publish ok", "daily: publish failed") + hand("21:44:49", True)
    assert pts(log) == [("failed", False, "20:00"), ("done", True, "21:44")], pts(log)
    # The older hand-written form, without the command, counts too.
    assert pts(FAILED + "=== 2026-10-27 20:31:00 publish by hand\ndaily: publish ok\n") == [
        ("failed", False, "20:00"), ("done", True, "20:31")]
    # A release that went out: no mark, whatever is published after it.
    ok = FAILED.replace("daily: publish failed", "daily: publish ok").replace("exited 1", "exited 0")
    assert pts(ok + hand("21:44:49", True)) == [("done", False, "20:00")]
    # A bare outcome line with no header is no publish of its own.
    other = FAILED.replace("daily: publish failed\n", "daily: commit/push failed: x\n")
    assert pts(other + "daily: publish ok\n") == [("failed", False, "20:00")]


def test_the_page_marks_the_point_at_its_minute() -> None:
    from aftd.status import _events
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        cfg = Config()
        cfg.log_dir = Path(t)
        cfg.read_at = []
        start = time.mktime(time.strptime(f"{DAY} 20:00:00", "%Y-%m-%d %H:%M:%S"))
        runs = [{"step": "publish", "start": start, "end": start + 270, "state": "failed"},
                {"step": "publish", "start": start + 8293, "end": start + 8293, "state": "done",
                 "point": True}]
        ev = _events(cfg, start, start + 9000, runs)
        assert ev[0]["state"] == "failed" and "point" not in ev[0]
        assert ev[1] == {"min": 138.2, "kind": "publish", "state": "done", "end": 138.2,
                         "label": "release", "point": True}, ev[1]


def test_a_queued_reading_ends_after_the_one_it_waited_for() -> None:
    # 30 October: a reading begun by hand at 12:38 waited on the read lock for
    # the 10:30 one; the exit at 12:58 is the 10:30 reading's.
    log = ("=== 2026-10-27 20:30:00 step read\ndriver: reading (agents)\n"
           "=== 2026-10-27 21:38:00 step read\ndriver: reading (agents)\n"
           "driver: step read exited 0 at 2026-10-27 21:58:00\n")
    got = [(time.strftime("%H:%M", time.localtime(r["start"])), r.get("rc"),
            r.get("end") and time.strftime("%H:%M", time.localtime(r["end"])))
           for r in runs_of(log)]
    assert got == [("20:30", 0, "21:58"), ("21:38", None, None)], got


def test_a_codex_session_still_running_is_working() -> None:
    # 16 December: session 3 of 04:19 ended at 14:24, while session 2 ran; its
    # exit was counted against that one, and the page said waiting all evening.
    ts = lambda x: time.mktime(time.strptime(x, "%Y-%m-%d %H:%M:%S"))  # noqa: E731
    start = ts("2026-12-16 20:00:00")

    def track(log: str, now: str) -> list[list]:
        with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
            cfg = Config()
            cfg.log_dir = Path(t)
            cfg.cc_agents, cfg.codex_hours = ["claude", "codex", "codex"], "always"
            cfg.codex_session_minutes = 600
            (cfg.log_dir / "inbox-cc-2026-12-16.log").write_text(log)
            return _frontier_track(cfg, start, ts(now))

    log = ("=== 2026-12-16 04:19:34 Codex session 2 (m): 7 urgent item(s), 0 session(s) running\n"
           "=== 2026-12-16 04:19:47 Codex session 3 (m): 7 urgent item(s), 1 session(s) running\n"
           "=== 2026-12-16 14:06:59 Codex session 2 exited 0\n"
           "=== 2026-12-16 14:07:17 Codex session 2 (m): 7 urgent item(s), 1 session(s) running\n"
           "=== 2026-12-16 14:24:34 Codex session 3 exited 0\n"
           "=== 2026-12-16 19:46:02 Claude Code session 1: 1 urgent item(s), 0 session(s) running\n"
           "=== 2026-12-16 20:06:23 Claude Code session 1 exited 0\n")
    assert track(log, "2026-12-16 21:00:00") == [[0.0, 60.0, "working"]]
    # Its exit ends it; one killed without an exit line ends at its time limit.
    assert track(log + "=== 2026-12-16 20:30:00 Codex session 2 exited 0\n",
                 "2026-12-16 21:00:00") == [[0.0, 25.0, "working"], [25.0, 60.0, "waiting"]]
    assert track(log, "2026-12-17 02:00:00")[-1][2] == "waiting"


if __name__ == "__main__":
    test_counts_as_the_news_entry()
    test_the_days_first_publish_is_marked_at_its_time()
    test_the_page_marks_the_point_at_its_minute()
    test_a_queued_reading_ends_after_the_one_it_waited_for()
    test_a_codex_session_still_running_is_working()
    print("ALL PASSED")
