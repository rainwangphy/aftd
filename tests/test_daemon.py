"""The daemon's pieces that need no Lean: the day it works for, its cores, its
spending record, and the daily steps it takes over while it runs.

Run with `python3 tests/test_daemon.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import datetime as dt
import fcntl
import json
import os
import time
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.daemon import (ENV, Daemon, daemon_owns, due_jobs, peak_ends, pick_cores,  # noqa: E402
                         publish_time, window_day)

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def main() -> int:
    os.environ.pop(ENV, None)
    tmp = Path(tempfile.mkdtemp(prefix="aftd-daemon-"))
    cfg = Config()
    cfg.db_path = tmp / "state" / "kb.sqlite3"
    cfg.db_path.parent.mkdir(parents=True)
    cfg.log_dir = tmp / "logs"

    t = dt.datetime(2026, 10, 17, 19, 59).timestamp()
    check("before 20:00 the work is today's", window_day(t, "20:00") == "2026-10-17")
    check("from 20:00 it is tomorrow's", window_day(t + 60, "20:00") == "2026-10-18")
    check("the publish time", publish_time("2026-10-17", "20:00") == t + 60)

    cores = pick_cores(4, sample_s=0.2)
    check("four distinct online cores", len(set(cores)) == min(4, os.cpu_count() or 4)
          and all(0 <= c < (os.cpu_count() or 1) for c in cores), str(cores))

    dm = Daemon(cfg, log=lambda m: None)
    check("nothing spent at first", dm.spent("2026-10-17") == 0.0)
    dm.save_spent("2026-10-17", 3.25)
    dm.save_spent("2026-10-18", 1.0)
    check("spending is kept per day", dm.spent("2026-10-17") == 3.25 and dm.spent("2026-10-18") == 1.0)
    # A lane that fails while warming Lean, before it loaded the day's
    # spending, saves 0 (2026-11-06): that must not wipe what was spent.
    dm.save_spent("2026-10-17", 0.0)
    check("a day's spending never goes down", dm.spent("2026-10-17") == 3.25)
    dm.save_spent("2026-10-17", 4.5)
    check("and still goes up", dm.spent("2026-10-17") == 4.5)

    check("not running", not dm.running())
    check("so the daily steps run as before", not daemon_owns("prove", cfg))
    fd = os.open(dm.lock_path, os.O_RDWR | os.O_CREAT)
    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    check("a held lock is a running daemon", dm.running())
    check("which owns prove, publish, explain and weekly",
          all(daemon_owns(p, cfg) for p in ("prove", "publish", "explain", "weekly")))
    check("but not read or report", not daemon_owns("read", cfg) and not daemon_owns("report", cfg))
    os.environ[ENV] = "1"
    check("and not inside the daemon itself", not daemon_owns("publish", cfg))
    os.environ.pop(ENV)

    from aftd.daily import Daily

    logged = []
    d = Daily(cfg, log=logged.append, day="2026-10-17")
    d.agents = lambda steps, lean: (_ for _ in ()).throw(AssertionError("ran"))
    d.run("prove")
    check("the daily's prove step leaves it to the daemon", any("daemon is running" in m for m in logged), str(logged))
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)

    ds_lane = Daemon(cfg, log=lambda m: None, lane="deepseek")
    check("no other lane running: no cores to share", dm.shared_cores("2026-10-18") is None)
    fd = os.open(ds_lane.lock_path, os.O_RDWR | os.O_CREAT)
    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
    ds_lane.info_path.write_text(json.dumps({"pid": os.getpid(), "day": "2026-10-18", "cores": [3, 5]}))
    check("the main lane restarting alone joins the running lane's cores",
          dm.shared_cores("2026-10-18") == [3, 5])
    check("but not a record for another day", dm.shared_cores("2026-10-19") is None)
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)

    dm.off_path.write_text("x")
    check("ensure leaves a stopped daemon off", "stopped" in dm.ensure())
    check("and stop says so", "stays off" in dm.stop())
    import signal as sg
    import subprocess as sp
    from aftd.daemon import SIGNALS_LOG, who_signalled
    killer = sp.Popen(["sleep", "7"])
    who_signalled(cfg.log_dir, "gemini", sg.SIGTERM)
    for _ in range(100):
        if (cfg.log_dir / SIGNALS_LOG).exists() and "got SIGTERM" in (cfg.log_dir / SIGNALS_LOG).read_text():
            break
        time.sleep(0.1)
    text = (cfg.log_dir / SIGNALS_LOG).read_text()
    killer.kill()
    check("a stop signal: who could have sent it is written down",
          "gemini" in text and "got SIGTERM" in text and "sleep 7" in text, text[-600:])
    check("and so is `aftd daemon stop`, with who ran it", "`aftd daemon stop`" in text)
    import aftd.daemon as dmod
    real_procs = dmod._procs
    crowd = {10_000 + i: (4071, 0, 1, "/lib/systemd/systemd-udevd") for i in range(60)}
    crowd[20_000] = (1, os.getuid(), 3, "sleep 9")
    dmod._procs = lambda: crowd
    try:
        (cfg.log_dir / SIGNALS_LOG).unlink()
        who_signalled(cfg.log_dir, "gemini", sg.SIGTERM)
        for _ in range(100):
            if (cfg.log_dir / SIGNALS_LOG).exists():
                break
            time.sleep(0.05)
    finally:
        dmod._procs = real_procs
    text = (cfg.log_dir / SIGNALS_LOG).read_text()
    check("this user's processes come before a crowd of root's",
          text.splitlines()[1].strip().startswith("20000 ") and "sleep 9" in text, text[:300])

    from aftd.llm import deepseek as ds

    utc = lambda *a: dt.datetime(*a, tzinfo=dt.timezone.utc).timestamp()  # noqa: E731
    check("DeepSeek: a weekday 02:00 UTC is peak", not ds.off_peak(utc(2026, 10, 19, 2, 0)))
    check("05:00 UTC is off-peak", ds.off_peak(utc(2026, 10, 19, 5, 0)))
    check("08:00 UTC is peak", not ds.off_peak(utc(2026, 10, 19, 8, 0)))
    check("12:00 UTC (20:00 in Beijing) is off-peak", ds.off_peak(utc(2026, 10, 19, 12, 0)))
    check("Saturday is off-peak all day", ds.off_peak(utc(2026, 10, 17, 2, 0)))
    check("the next peak after Saturday is Monday 01:00 UTC",
          ds.next_peak(utc(2026, 10, 17, 14, 0)) == utc(2026, 10, 19, 1, 0))
    due = utc(2026, 10, 19, 12, 0)
    check("in the margin before a peak the lane idles until the peak is over",
          peak_ends(utc(2026, 10, 19, 0, 45), due) == utc(2026, 10, 19, 4, 0))
    check("and inside a peak too", peak_ends(utc(2026, 10, 19, 2, 0), due) == utc(2026, 10, 19, 4, 0))
    check("but never past the publish", peak_ends(utc(2026, 10, 19, 9, 50), utc(2026, 10, 19, 9, 55)) == utc(2026, 10, 19, 9, 55))
    full = ds.estimate_cost("deepseek-flash", 1_000_000, 1_000_000) / (
        ds.OFF_PEAK_FACTOR if ds.off_peak() else 1.0)
    check("flash at peak: $0.30 in, $1.20 out per million", abs(full - 1.50) < 1e-9, str(full))
    lane = Daemon(cfg, lane="deepseek")
    check("the DeepSeek lane has its own lock and spending",
          lane.lock_path.name == "daemon-deepseek.lock" and lane.spent_path != dm.spent_path
          and lane.off_path == dm.off_path)
    check("four lanes when scheduler_lane, deepseek_lane and formalize_lane",
          [x.lane for x in dm.lanes()] == ["scheduler", "gemini", "deepseek", "formalize"])
    old = Daemon(cfg, lane="main")
    check("main is the gemini lane's old name, with its files",
          old.lane == "gemini" and old.lock_path == dm.lock_path and old.spent_path == dm.spent_path)
    sch = Daemon(cfg, lane="scheduler")
    check("the scheduler has no cap and shares no cores",
          sch.cap() == 0.0 and sch.lock_path.name == "daemon-scheduler.lock")
    fl = Daemon(cfg, lane="formalize")
    check("the formalize lane has its own lock, spending and cap",
          fl.lock_path.name == "daemon-formalize.lock" and fl.spent_path != dm.spent_path
          and fl.cap() == cfg.formalize_cost_usd and dm.cap() == cfg.daemon_cost_usd)

    # The publish waits for no lane: the next day starts counting before it.
    from aftd.kb import Store

    def starts() -> list[dict]:
        return [json.loads(p) for (p,) in Store(cfg.db_path).conn.execute(
            "SELECT payload FROM events WHERE agent='daily' AND kind='daily_start'")]

    dm.start_next_day()
    nxt = window_day(dt.datetime.now().timestamp(), cfg.daemon_publish)
    check("the publish opens the next day's count first",
          [s["day"] for s in starts()] == [nxt] and starts()[0]["seq0"] == 0, str(starts()))
    dm.start_next_day()
    check("and keeps a start already recorded", len(starts()) == 1)

    import subprocess as sp
    calls, real = [], sp.call
    sp.call = lambda cmd, **kw: calls.append(cmd) or 0
    try:
        dm.log = lambda m: None
        cfg.log_dir.mkdir(parents=True, exist_ok=True)
        dm.publish("2026-10-17")
    finally:
        sp.call = real
    check("the publish runs in a process of its own: publish, weekly, explain",
          len(calls) == 1 and calls[0][:2] == ["setsid", "-f"]
          and all(f"--step {s}" in calls[0][-1] for s in ("publish", "weekly", "explain")), str(calls))
    job = calls[0][-1]
    check("... and starts the frontier's inbox after the release, before the explanations",
          "setsid -f zsh scripts/inbox_cc.sh </dev/null >>logs/daily.cron.log 2>&1; " in job
          and job.index("--step weekly") < job.index("inbox_cc.sh") < job.index("--step explain"), job)
    check("the job is valid shell", sp.run(["bash", "-n", "-c", job]).returncode == 0, job)

    at = lambda hm: dt.datetime(2026, 10, 22, *map(int, hm.split(":"))).timestamp()  # noqa: E731
    cfg.read_at = ["10:30", "12:30"]
    cfg.status_minutes = 0
    cfg.checks_hourly = False
    check("only the inbox at 10:00", [j[0] for j in due_jobs(cfg, {}, at("10:00"))] == ["inbox"])
    jobs = due_jobs(cfg, {}, at("10:35"))
    check("the 10:30 reading and the hour's inbox at 10:35",
          [j[0] for j in jobs] == ["read 10:30", "inbox"], str(jobs))
    done = {k: v for k, v, _, _ in jobs}
    check("each once", due_jobs(cfg, done, at("10:50")) == [])
    check("the inbox again every half hour",
          [j[0] for j in due_jobs(cfg, done, at("11:05"))] == ["inbox"]
          and [j[0] for j in due_jobs(cfg, done, at("11:31"))] == ["inbox"])
    done11 = {**done, "inbox": due_jobs(cfg, done, at("11:05"))[0][1]}
    check("once per half hour", due_jobs(cfg, done11, at("11:20")) == []
          and [j[0] for j in due_jobs(cfg, done11, at("11:30"))] == ["inbox"])
    check("the second reading at 12:30",
          "read 12:30" in [j[0] for j in due_jobs(cfg, done, at("12:40"))])
    cfg.checks_hourly = True
    ck = [j for j in due_jobs(cfg, {}, at("12:16")) if j[0] == "checks"]
    check("the consistency checks hourly, from a quarter past",
          not [j for j in due_jobs(cfg, {}, at("12:14")) if j[0] == "checks"]
          and len(ck) == 1 and ck[0][2] == "scripts/checks.sh"
          and not [j for j in due_jobs(cfg, {"checks": ck[0][1]}, at("12:59")) if j[0] == "checks"])
    cfg.checks_hourly = False
    cfg.status_minutes = 10
    st = [j for j in due_jobs(cfg, {}, at("12:41")) if j[0] == "status"]
    check("the status page every ten minutes", len(st) == 1 and st[0][2] == "scripts/status_push.sh")
    check("once per slot", not [j for j in due_jobs(cfg, {"status": st[0][1]}, at("12:49"))
                                if j[0] == "status"]
          and [j for j in due_jobs(cfg, {"status": st[0][1]}, at("12:50")) if j[0] == "status"])
    from aftd.status import describe
    check("the page names no declaration",
          describe("  prover -> secret_lemma_name  (attempt 1, topic graphs, depth 0)")
          == ("working", "Proving: graphs")
          and "secret" not in describe("  secret_lemma_name: prover escalated -> manager decompose")[1])
    check("peak hours: waiting", describe("daemon: DeepSeek peak hours; idle until 2026-10-22 12:00")[0]
          == "waiting")

    from aftd.status import _points
    import tempfile as _tf
    log = Path(_tf.mkdtemp()) / "daemon-formalize-2026-10-22.log"
    log.write_text("20:05:00 a\n23:59:00 b\n00:10:00 c\n19:54:49 d\n20:10:00 e\n")
    start = time.mktime(time.strptime("2026-10-21 20:00:00", "%Y-%m-%d %H:%M:%S"))
    pts = _points(log, start, "20:00")
    day = lambda t: time.strftime("%m-%d %H:%M", time.localtime(t))
    check("a lane busy past the release is dated that evening, not the evening before",
          [day(t) for t, _ in pts] == ["10-21 20:05", "10-21 23:59", "10-22 00:10",
                                       "10-22 19:54", "10-22 20:10"], str([day(t) for t, _ in pts]))


    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
