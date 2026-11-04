"""A day in fast-forward: the scheduling pieces run together on a simulated clock.

Each piece had its own tests, and still on 1-2 November three bugs lived
where they meet: sessions that failed at once used up the proposing lane's
day, a Claude Code session kept Codex from its deep items, and a campaign
given up left nobody told. Here the scheduler's jobs (daemon.py `due_jobs`),
the frontier sessions (kb/inbox.py `session_due`, each agent counting its
own sessions, as scripts/inbox_cc.sh does) and the proposing lane
(daemon.py `propose_due`, `propose_unstart`) are driven minute by minute
through one day, from the 20:00 release to the next, and what each queue
saw is checked: everything due ran, on time, once, and nothing waited for
an agent that could not take it.
"""

from __future__ import annotations

import datetime as dt
import json
import os
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.daemon import due_jobs, propose_due, propose_unstart, window_day  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import inbox as ib  # noqa: E402

START = dt.datetime(2026, 11, 2, 20, 0).timestamp()  # a release
MINUTES = 24 * 60


def minutes():
    for m in range(MINUTES):
        yield m, START + 60 * m


def setup() -> tuple[Config, Store]:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-day-"))
    cfg = Config()
    cfg.root, cfg.db_path, cfg.log_dir = tmp, tmp / "state" / "kb.sqlite3", tmp / "logs"
    cfg.log_dir.mkdir(parents=True)
    cfg.read_at = ["10:30", "13:30"]
    cfg.status_minutes, cfg.checks_hourly = 5, True
    cfg.long_compute_parallel, cfg.reuse_sweep_hours = 2, 0
    cfg.campaign_autopick, cfg.codex_give_up_stuck = True, True
    cfg.claude_code, cfg.cc_agents = True, ["claude", "codex"]
    cfg.cc_hours, cfg.codex_hours = "11:30-19:30", "always"
    cfg.proposing_lane, cfg.propose_sessions, cfg.propose_gap_minutes = True, 3, 480
    cfg.daemon_publish = "20:00"
    return cfg, Store(cfg.db_path)


def test_scheduler_jobs_once_each_on_time():
    cfg, store = setup()
    cfg.codex_campaign = []  # no campaign: a pick is due, once
    # The state the scheduler kept from the day before: that day's readings done.
    today = time.strftime("%Y-%m-%d", time.localtime(START))
    done: dict = {"read 10:30": today, "read 13:30": today}
    ran: dict[str, list[float]] = {}
    for _, t in minutes():
        for key, value, script, _ in due_jobs(cfg, done, t):
            done[key] = value
            ran.setdefault(key, []).append(t)
            if key == "campaign pick":  # the session writes its candidates
                d = cfg.root / "state" / "campaigns"
                d.mkdir(parents=True, exist_ok=True)
                (d / f"candidates-{value}.md").write_text("# picks\n")
    hm = lambda t: time.strftime("%H:%M", time.localtime(t))  # noqa: E731
    assert [hm(t) for t in ran["read 10:30"]] == ["10:30"], ran["read 10:30"]
    assert [hm(t) for t in ran["read 13:30"]] == ["13:30"]
    assert len(ran["inbox"]) == 48 and all(hm(t)[3:] in ("00", "30") for t in ran["inbox"])
    assert len(ran["checks"]) == 24 and all(hm(t)[3:] == "15" for t in ran["checks"])
    assert len(ran["status"]) == MINUTES // 5
    assert len(ran["jobs"]) == MINUTES // 10
    assert len(ran["campaign pick"]) == 1, "no campaign worked: one pick, then its candidates wait"
    assert "reuse" not in ran  # off


def test_campaign_pick_once_when_all_given_up():
    cfg, store = setup()
    store.add_node(name="goal", kind="theorem", topic="t", statement="theorem goal : True",
                   status="stated")
    cfg.codex_campaign = ["goal"]
    box = ib.Inbox(store)
    for k in range(cfg.codex_deep_sessions):  # its sessions, all spent
        it = box.add("deep", "goal", why="campaign", meta={"campaign": True, "session": k})
        box.next(by="Codex", agent="codex")
        box.close(box.get(it.id), "returned", f"session {k + 1}")
    it = box.add("deep", "goal", why="harvest", meta={"campaign": True, "harvest": True})
    box.next(by="Codex", agent="codex")
    box.close(box.get(it.id), "returned", "harvested")
    done, picks = {}, []
    for _, t in minutes():
        for key, value, _, _ in due_jobs(cfg, done, t):
            done[key] = value
            if key == "campaign pick":
                picks.append(t)
                d = cfg.root / "state" / "campaigns"
                d.mkdir(parents=True, exist_ok=True)
                (d / f"candidates-{value}.md").write_text("# picks\n")
    assert len(picks) == 1, picks
    assert ib.campaign_fill(store, cfg, box) == [], "a campaign given up is not filled again"


def test_codex_takes_deep_items_while_claude_works():
    """Every half hour each agent asks `session_due` with its own sessions."""
    cfg, store = setup()
    # Codex idle but for what only it can take: out of its hours it starts
    # for urgent and deep items alone, so the prove items wait for Claude Code.
    cfg.codex_hours = "03:00-03:01"
    box = ib.Inbox(store)
    for k in range(4):
        store.add_node(name=f"lemma_{k}", kind="theorem", topic="t",
                       statement=f"theorem lemma_{k} : True", status="stated")
        box.add("prove", f"lemma_{k}", why="handed up")
    running: dict[str, float] = {}  # agent -> session end
    starts: dict[str, list[float]] = {"claude": [], "codex": []}
    deep_at, deep_taken = None, None
    for m, t in minutes():
        if time.strftime("%H:%M", time.localtime(t)) == "11:40" and deep_at is None:
            store.add_node(name="campaign_goal", kind="theorem", topic="t",
                           statement="theorem campaign_goal : True", status="stated")
            box.add("deep", "campaign_goal", why="campaign", meta={"campaign": True, "session": 0})
            deep_at = t
        for a in list(running):
            if t >= running[a]:
                del running[a]
        if m % 30:
            continue
        for a in ("claude", "codex"):
            if a in running:
                continue
            busy = 1 if a in running else 0  # its own sessions only
            if ib.session_due(box, cfg, now=t, busy=busy, agent=a):
                starts[a].append(t)
                running[a] = t + (8 * 3600 if a == "claude" else 3 * 3600)
                it = box.next(by="Codex" if a == "codex" else "Claude Code", agent=a,
                              urgent_only=not ib.in_hours(ib.agent_hours(cfg, a), t), cfg=cfg)
                if it is not None and it.kind == "deep":
                    deep_taken = t
    hm = lambda t: time.strftime("%H:%M", time.localtime(t))  # noqa: E731
    assert [hm(t) for t in starts["claude"]] == ["11:30"], [hm(t) for t in starts["claude"]]
    assert deep_taken is not None and deep_taken - deep_at <= 30 * 60, \
        f"the deep item waited: {hm(deep_at)} -> {hm(deep_taken) if deep_taken else 'never'}"


def test_proposing_day_survives_failed_starts():
    """The night's first two sessions fail at once (out of credits): they do
    not use up the day, and three real sessions still run."""
    cfg, store = setup()
    state = cfg.db_path.parent / "proposing.json"
    limited = cfg.log_dir / f".inbox-cc.limited.{cfg.propose_agent}"
    day = window_day(START + 60, cfg.daemon_publish)
    real, failures = [], 0
    for _, t in minutes():
        why = propose_due(cfg, day, state, now=t)
        if not why.startswith("start"):
            continue
        done = json.loads(state.read_text()) if state.exists() else {}
        if done.get("day") != day:
            done = {"day": day, "starts": []}
        done["starts"].append(t)
        state.write_text(json.dumps(done))
        if failures < 2:  # propose.sh: exited 1 within minutes
            failures += 1
            propose_unstart(t + 30, cfg)
            limited.touch()
            os.utime(limited, (t + 30, t + 30))
        else:
            real.append(t)
    hm = lambda t: time.strftime("%H:%M", time.localtime(t))  # noqa: E731
    assert failures == 2 and len(real) == 3, [hm(t) for t in real]
    assert real[0] - START >= 2 * 3600 - 120, "each failure waits an hour"


def main() -> int:
    tests = [v for k, v in globals().items() if k.startswith("test_")]
    fails = 0
    for fn in tests:
        try:
            fn()
            print(f"  PASS  {fn.__name__}")
        except AssertionError as e:
            fails += 1
            print(f"  FAIL  {fn.__name__}: {e}")
    print("\nALL PASSED" if not fails else f"\n{fails} FAILURE(S)")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
