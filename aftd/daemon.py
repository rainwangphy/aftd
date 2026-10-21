"""The agents, running all the time.

A day used to be one run: the agents proved for a few hours in the daily's
step 5 and were idle the rest of the day. The daemon proves without stopping:
it takes the next ready statement as soon as the last one is done, formalizes
earlier days' list entries when the queue runs dry, and sleeps only when there
is nothing at all. At `daemon_publish` (20:00) a process of its own publishes
the day (News, commit, push, site), its explanations and, on a Sunday, the
weekly report, while the lane finishes the statement in hand and starts again
as a fresh process: the code the
day's Claude Code pulled or fixed, a fresh Lean, the least busy cores.

Claude Code still runs from cron at 11:30 (scripts/daily_cc.sh): it reads,
states, poses and works the research threads, then proves what it kept. With
the daemon running, the daily's steps `prove`, `publish`, `explain` and
`weekly` are the daemon's, and refuse to run from anywhere else.

The day is the stretch up to the next publish: work done after 20:00 belongs
to tomorrow. Spending is capped per day (`daemon_cost_usd`) and kept in
state/daemon-spent.json, so a restart does not reset it. It runs nice 19 on
`daemon_cores` of the machine's least busy cores, and so do the Lean processes
it starts.

The DeepSeek lane (`--lane deepseek`, on when `deepseek_lane`) proves beside
it with deepseek-flash, on the same cores, only in DeepSeek's off-peak hours
(half price), under its own cap (`deepseek_cost_usd`). It formalizes, triages
and publishes nothing: the main lane does, without waiting for it. Claims
are atomic in the database, so the two never work the same statement.

The formalize lane (`--lane formalize`, on when `formalize_lane`) turns the
open-problem list's entries into Lean statements, with the main lane's model,
under its own cap (`formalize_cost_usd`). It proves nothing, so the main lane
proves from the publish on instead of formalizing for hours first; and the
main lane no longer formalizes. The publish does not wait for it either: a
statement it is still stating goes out with the next day's.

    aftd daemon run       the loop itself (in the foreground; --lane deepseek|formalize)
    aftd daemon ensure    start it in the background if it is not running
                          (cron, every 5 minutes)
    aftd daemon status    running or not, the day, cores, spending
    aftd daemon stop      stop after the statement in hand; ensure leaves it off
    aftd daemon start     clear the stop and start it
    aftd daemon cores     the cores to use (the daemon's, or the least busy now)
"""

from __future__ import annotations

import datetime as dt
import fcntl
import json
import os
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Callable

from .config import Config

ENV = "AFTD_DAEMON"  # set in the daemon and the steps it runs


# ------------------------------------------------------------------ helpers
def pick_cores(n: int, sample_s: float = 2.0) -> list[int]:
    """The `n` least busy online cores, measured over `sample_s` seconds."""

    def read() -> dict[int, tuple[int, int]]:
        out = {}
        for line in Path("/proc/stat").read_text().splitlines():
            if line.startswith("cpu") and line[3:4].isdigit():
                f = line.split()
                v = [int(x) for x in f[1:]]
                idle = v[3] + (v[4] if len(v) > 4 else 0)
                out[int(f[0][3:])] = (idle, sum(v))
        return out

    try:
        a = read()
        time.sleep(sample_s)
        b = read()
    except OSError:
        return list(range(min(n, os.cpu_count() or n)))
    busy = {}
    for c in b:
        if c in a:
            di, dt_ = b[c][0] - a[c][0], b[c][1] - a[c][1]
            busy[c] = 1.0 - (di / dt_ if dt_ else 1.0)
    return sorted(sorted(busy, key=lambda c: (busy[c], c))[:n])


def _alive(pid) -> bool:
    try:
        os.kill(int(pid), 0)
    except (ProcessLookupError, ValueError, TypeError):
        return False
    except PermissionError:
        return True
    return True


def parse_hhmm(s: str) -> tuple[int, int]:
    h, m = s.split(":")
    return int(h), int(m)


def publish_time(day: str, hhmm: str) -> float:
    h, m = parse_hhmm(hhmm)
    d = dt.date.fromisoformat(day)
    return dt.datetime(d.year, d.month, d.day, h, m).timestamp()


def window_day(now: float, hhmm: str) -> str:
    """The day the work done at `now` belongs to: the date of the next publish."""
    today = dt.date.fromtimestamp(now)
    if now >= publish_time(today.isoformat(), hhmm):
        today += dt.timedelta(days=1)
    return today.isoformat()


def peak_ends(now: float, due: float) -> float:
    """When the DeepSeek peak stretch under way, or about to start, is over
    (`due` at the latest). Counting from the stretch's start, not from `now`:
    in the margin before a peak it is still off-peak, and a nap until the next
    off-peak minute would be no nap at all."""
    from .llm import deepseek as ds

    t = ds.next_peak(now)
    while t < due and not ds.off_peak(t):
        t += 60
    return min(t, due)


class Daemon:
    def __init__(self, cfg: Config, log: Callable[[str], None] | None = None,
                 lane: str = "main"):
        self.cfg = cfg
        self.lane = lane
        state = cfg.db_path.parent
        self.sfx = sfx = "" if lane == "main" else f"-{lane}"
        self.lock_path = state / f"daemon{sfx}.lock"
        self.off_path = state / "daemon.off"  # stops every lane
        self.spent_path = state / f"daemon{sfx}-spent.json"
        self.info_path = state / f"daemon{sfx}.json"
        self.log = log or (lambda m: print(m, flush=True))
        self._lock_fd: int | None = None

    # ------------------------------------------------------------- control
    def running(self) -> bool:
        """Whether a daemon holds the lock (cheap: no lock taken)."""
        try:
            fd = os.open(self.lock_path, os.O_RDWR | os.O_CREAT, 0o644)
        except OSError:
            return False
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            return True
        else:
            fcntl.flock(fd, fcntl.LOCK_UN)
            return False
        finally:
            os.close(fd)

    def info(self) -> dict:
        try:
            return json.loads(self.info_path.read_text())
        except (OSError, ValueError):
            return {}

    def spent(self, day: str) -> float:
        try:
            return float(json.loads(self.spent_path.read_text()).get(day, 0.0))
        except (OSError, ValueError):
            return 0.0

    def save_spent(self, day: str, cost: float) -> None:
        try:
            d = json.loads(self.spent_path.read_text())
        except (OSError, ValueError):
            d = {}
        d[day] = round(cost, 4)
        keep = sorted(d)[-30:]
        tmp = self.spent_path.with_suffix(".tmp")
        tmp.write_text(json.dumps({k: d[k] for k in keep}, indent=1))
        tmp.replace(self.spent_path)

    def lanes(self) -> list["Daemon"]:
        out = [Daemon(self.cfg, self.log, "main")]
        if self.cfg.deepseek_lane:
            out.append(Daemon(self.cfg, self.log, "deepseek"))
        if self.cfg.formalize_lane:
            out.append(Daemon(self.cfg, self.log, "formalize"))
        return out

    def cap(self) -> float:
        """This lane's spending cap per day."""
        return {"deepseek": self.cfg.deepseek_cost_usd,
                "formalize": self.cfg.formalize_cost_usd}.get(self.lane, self.cfg.daemon_cost_usd)

    def ensure(self) -> str:
        return "; ".join(f"{d.lane}: {d.ensure_one()}" for d in self.lanes())

    def ensure_one(self) -> str:
        if self.off_path.exists():
            return "stopped by `aftd daemon stop`; `aftd daemon start` clears it"
        if self.running():
            return "running"
        logs = self.cfg.log_dir
        logs.mkdir(parents=True, exist_ok=True)
        out = open(logs / "daemon.out", "a")
        p = subprocess.Popen([sys.executable, "-m", "aftd", "daemon", "run", "--lane", self.lane],
                             cwd=self.cfg.root,
                             stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT,
                             start_new_session=True)
        return f"started (pid {p.pid})"

    def stop(self) -> str:
        self.off_path.write_text(time.strftime("%Y-%m-%d %H:%M:%S\n"))
        out = []
        for d in self.lanes():
            pid = d.info().get("pid")
            if pid and d.running():
                try:
                    os.kill(int(pid), signal.SIGTERM)
                    out.append(f"{d.lane}: stopping pid {pid} after the statement in hand")
                    continue
                except ProcessLookupError:
                    pass
            out.append(f"{d.lane}: not running")
        return "; ".join(out) + "; it stays off until `aftd daemon start`"

    def start(self) -> str:
        self.off_path.unlink(missing_ok=True)
        return self.ensure()

    def shared_cores(self, day: str, wait_s: float = 180.0) -> list[int] | None:
        """The other lane's cores, so AFTD stays within daemon_cores: a lane
        that restarts alone joins the one still running. Only a record for
        `day` written by a live process counts (after a publish both lanes
        execv with their pids unchanged). The second lane waits up to `wait_s`
        for the main lane's when both start together; the main lane does not
        wait."""
        end = time.time() + (0 if self.lane == "main" else wait_s)
        for other in self.lanes():
            if other.lane == self.lane:
                continue
            while other.running():
                info = other.info()
                if info.get("cores") and info.get("day") == day and _alive(info.get("pid")):
                    return info["cores"]
                if time.time() >= end:
                    break
                time.sleep(3)
        return None

    # ---------------------------------------------------------------- run
    def run(self) -> int:
        fd = os.open(self.lock_path, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError:
            self.log("daemon: another daemon is running")
            return 1
        self._lock_fd = fd
        cfg = self.cfg
        now = time.time()
        # For a trial run: an earlier publish time, and no publish at it.
        cfg.daemon_publish = os.environ.get("AFTD_DAEMON_PUBLISH") or cfg.daemon_publish
        day = window_day(now, cfg.daemon_publish)
        due = publish_time(day, cfg.daemon_publish)
        logfile = cfg.log_dir / f"daemon{self.sfx}-{day}.log"
        logfile.parent.mkdir(parents=True, exist_ok=True)
        fh = open(logfile, "a", buffering=1)

        def log(m: str) -> None:
            line = f"{time.strftime('%H:%M:%S')} {m}"
            fh.write(line + "\n")

        self.log = log
        cores = self.shared_cores(day) or pick_cores(cfg.daemon_cores)
        try:
            os.sched_setaffinity(0, cores)
        except OSError as e:
            log(f"daemon: could not pin to cores {cores}: {e}")
        try:
            os.setpriority(os.PRIO_PROCESS, 0, 19)
        except OSError:
            pass
        home = Path.home()
        os.environ["PATH"] = f"{home}/.elan/bin:{home}/.local/bin:" + os.environ.get("PATH", "")
        os.environ["LEAN_NUM_THREADS"] = str(len(cores))
        os.environ["AFTD_DAY"] = day
        os.environ[ENV] = "1"
        self.info_path.write_text(json.dumps({
            "pid": os.getpid(), "day": day, "cores": cores, "started": now,
            "publish_at": due, "lane": self.lane}, indent=1))
        deepseek = self.lane == "deepseek"
        formalizing = self.lane == "formalize"
        cap = self.cap()
        if deepseek:
            from .llm import deepseek as ds

            cfg.provider = "deepseek"
            for role in ("manager", "proposer", "prover", "verifier", "interpreter", "scout", "referee"):
                spec = getattr(cfg, role, None)
                if spec is not None:
                    spec.model = cfg.deepseek_model
        log(f"daemon: pid {os.getpid()}, day {day}, publish at "
            f"{time.strftime('%Y-%m-%d %H:%M', time.localtime(due))}, cores {cores}, "
            f"lane {self.lane}, cap ${cap:g} (spent ${self.spent(day):.2f})")

        from .daily import Daily

        cfg.daily_cost_usd = cap
        if formalizing:
            cfg.daily_formalize_share = 1.0  # the lane's whole cap is for it
        cfg.daily_hours = max(0.01, (due - now) / 3600)
        d = Daily(cfg, log=log, day=day)
        stopped = {"why": ""}

        def stop_wanted() -> bool:
            return bool(d.orch and d.orch.state.stop) or self.off_path.exists()

        def nap(seconds: float) -> None:
            end = min(time.time() + seconds, due)
            while time.time() < end and not stop_wanted():
                time.sleep(min(30.0, max(0.0, end - time.time())))

        def begin() -> None:
            # Before the first step: what was spent today counts against the cap,
            # and what the steps spend is kept on disk as they go.
            d.orch.state.cost = self.spent(day)
            budget = d.over_budget

            def over_budget(share: float = 1.0) -> str:
                self.save_spent(day, d.orch.state.cost)
                if self.off_path.exists():
                    d.orch.state.stop = True
                why = budget(share)
                if not why and deepseek and (
                        not ds.off_peak()
                        or ds.next_peak() - time.time() < cfg.deepseek_peak_margin_minutes * 60):
                    why = "DeepSeek peak hours"
                return why

            d.over_budget = over_budget

        def loop() -> None:
            tried: dict[str, int] = {}
            last_formalize = 0.0
            while True:
                if stop_wanted():
                    stopped["why"] = "stop requested"
                    return
                if time.time() >= due:
                    return
                why = d.over_budget()
                if why.startswith("cost cap"):
                    log(f"daemon: {why} reached; idle until the publish")
                    nap(due - time.time())
                    continue
                if why == "DeepSeek peak hours":
                    t = peak_ends(time.time(), due)
                    log("daemon: DeepSeek peak hours; idle until "
                        + time.strftime("%Y-%m-%d %H:%M", time.localtime(t)))
                    nap(t - time.time())
                    continue
                n0 = len(d.proven)
                if not deepseek:
                    d.triage()
                d.prove(tried)
                if len(d.proven) > n0:
                    log(f"daemon: {len(d.proven)} proved so far today")
                if d.over_budget():
                    continue
                if not deepseek and not cfg.formalize_lane and time.time() - last_formalize >= 3600:
                    last_formalize = time.time()
                    before = dict(d.report.formalized)
                    d.formalize()
                    if d.report.formalized != before:
                        continue
                log(f"daemon: nothing ready; next look in {cfg.daemon_idle_minutes:g} min")
                nap(cfg.daemon_idle_minutes * 60)

        def formalize_loop() -> None:
            # A pass takes up to `daily_formalize` entries, and an entry is
            # tried at most twice: the passes run dry and the lane naps until
            # the scout or Claude Code adds entries.
            posed = False
            while not stop_wanted() and time.time() < due:
                why = d.over_budget()
                if why:
                    log(f"daemon: {why} reached; idle until the publish")
                    nap(due - time.time())
                    continue
                before = (dict(d.report.formalized), dict(d.report.results_stated))
                d.formalize()
                if (d.report.formalized, d.report.results_stated) == before and not posed:
                    # The queue is dry: the day's questions from the knowledge
                    # base, pitched for Claude Code's review.
                    posed = True
                    d.pose_from_kb()
                    continue
                if (d.report.formalized, d.report.results_stated) == before:
                    log("daemon: nothing to formalize; next look in 60 min")
                    nap(3600)
            if stop_wanted():
                stopped["why"] = "stop requested"

        if deepseek:
            steps = [begin, loop]
        elif formalizing:
            steps = [begin, formalize_loop]
        else:
            # Without its own lane, the main lane formalizes at the start of
            # each day too: with retries always waiting, the queue may never run dry.
            steps = [begin, d.rebalance, *([] if cfg.formalize_lane else [d.formalize]), loop]
        # The publish starts at `due` on a thread of its own, in a process of
        # its own: not after the attempt the lane is in the middle of (one held
        # the 2026-10-21 publish for 20 minutes).
        published: list[bool] = []

        def publish_now() -> None:
            if not published and not stop_wanted():
                published.append(True)
                try:
                    self.publish(day)
                except Exception as e:  # noqa: BLE001 -- the lane goes on proving
                    log(f"daemon: the publish failed to start: {type(e).__name__}: {e}")

        timer = None
        if self.lane == "main" and not os.environ.get("AFTD_DAEMON_NO_PUBLISH"):
            timer = threading.Timer(max(0.0, due - time.time()), publish_now)
            timer.daemon = True
            timer.start()
        try:
            d.agents(steps, lean=True)
        except Exception as e:  # noqa: BLE001 -- cron's ensure restarts it
            log(f"daemon: the loop failed: {type(e).__name__}: {e}")
            if getattr(d, "orch", None) is not None:
                self.save_spent(day, d.orch.state.cost)
            return 1
        if d.orch is not None:
            self.save_spent(day, d.orch.state.cost)
        if stopped["why"] or self.off_path.exists():
            log(f"daemon: stopped ({stopped['why'] or 'stop requested'})")
            return 0
        if timer is not None and time.time() >= due:
            timer.cancel()
            publish_now()  # the timer's, unless it has run
        log("daemon: starting afresh")
        fh.flush()
        os.execv(sys.executable, [sys.executable, "-m", "aftd", "daemon", "run", "--lane", self.lane])
        return 0  # not reached

    def start_next_day(self) -> None:
        """Record the next day's `daily_start` now (as `Daily.start` would, and
        it keeps a start already recorded): its `seq0` puts every proof from
        here on in the next day's count."""
        from .kb import Store

        nxt = window_day(time.time(), self.cfg.daemon_publish)
        store = Store(self.cfg.db_path)
        if not any(json.loads(p).get("day") == nxt for (p,) in store.conn.execute(
                "SELECT payload FROM events WHERE agent='daily' AND kind='daily_start'")):
            seq0 = store.conn.execute("SELECT COALESCE(MAX(proved_seq), 0) FROM nodes").fetchone()[0]
            store.log("daily", "daily_start", None, day=nxt, seq0=seq0, t0=time.time())

    def publish(self, day: str) -> None:
        """The day's steps after the proving, as the daily runs them, in a
        process of their own (`setsid -f`, so the daemon's execv leaves no
        zombie): they wait for no lane, and no lane waits for them. The next
        day starts counting first, so a proof finished during the publish is
        the next day's, not lost between the two."""
        self.start_next_day()
        # The daemon's own Python: under cron, `python3` on PATH is the
        # system's, which may be too old for aftd.
        env = dict(os.environ, AFTD_DAY=day, **{ENV: "1"})
        env.setdefault("AFTD_PYTHON", sys.executable)
        env["PATH"] = f"{Path(sys.executable).parent}:{env.get('PATH', '')}"
        # publish, weekly, then explain (an hour or two on a day with many
        # proofs), one after another, on the daemon's cores and priority.
        job = "".join(
            f'echo "=== $(date \'+%Y-%m-%d %H:%M:%S\') step {step} (daemon)"; '
            f'zsh scripts/daily.sh --step {step}; echo "driver: step {step} exited $?"; '
            for step in ("publish", "weekly", "explain"))
        with open(self.cfg.log_dir / "daily.log", "a") as out:
            subprocess.call(["setsid", "-f", "zsh", "-c", job], cwd=self.cfg.root, env=env,
                            stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT)
        self.log("daemon: the publish started in its own process (publish, weekly, explain)")


def daemon_owns(phase: str, cfg: Config) -> bool:
    """Whether a step must leave `phase` to a running daemon."""
    if os.environ.get(ENV) or phase not in ("prove", "publish", "explain", "weekly", "machine", "all"):
        return False
    return Daemon(cfg).running()
