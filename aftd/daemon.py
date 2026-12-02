"""The agents, running all the time.

A day used to be one run: the agents proved for a few hours in the daily's
step 5 and were idle the rest of the day. The daemon proves without stopping,
in lanes, each its own process:

- the gemini lane (formerly main) proves with the configured agents: it takes
  the next ready statement as soon as the last one is done and sleeps only
  when there is nothing to prove; the Manager splits what it fails on, and
  what still fails it hands up to Claude Code's inbox (kb/inbox.py);
- the DeepSeek lane (`deepseek_lane`) proves beside it with deepseek-flash,
  only in DeepSeek's off-peak hours (half price), under its own cap
  (`deepseek_cost_usd`). Claims are atomic in the database, so no two lanes
  work the same statement;
- the formalize lane (`formalize_lane`) turns the open-problem list's entries
  and the papers' results into Lean statements, every one first, under its
  own cap (`formalize_cost_usd`); what it cannot state it hands up;
- the scheduler lane (`scheduler_lane`) keeps the clock and nothing else, no
  model and no Lean, so no stuck call or proof can hold it up: the day's
  items for Claude Code's inbox, the scout's readings (`read_at`), Claude
  Code's sessions every half hour (scripts/inbox_cc.sh) and, at `daemon_publish`
  (20:00), the publication -- News, commit, push, site, explanations and on
  a Sunday the weekly report -- in a process of its own;
- the proposing lane (`proposing_lane`) raises new questions: a few times a
  day it starts a session of `propose_agent` (Codex; scripts/propose.sh),
  which pitches through `aftd candidates pitch` to the Referee, and what
  passes waits for Claude Code's review. Adopted, a question is the first
  the formalize lane states.

Each lane finishes the step in hand after 20:00 and starts again as a fresh
process: the day's code, a fresh Lean, the least busy cores. With the daemon
running, the daily's steps `prove`, `publish`, `explain` and `weekly` are the
daemon's, and refuse to run from anywhere else.

The day is the stretch up to the next publish: work done after 20:00 belongs
to tomorrow. Spending is capped per lane and day and kept in
state/daemon*-spent.json, so a restart does not reset it. The lanes run nice
19 on `daemon_cores` of the machine's least busy cores, and so do the Lean
processes they start.

    aftd daemon run       the loop itself (in the foreground; --lane gemini|deepseek|formalize|scheduler|proposing)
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
import re
import signal
import subprocess
import sys
import threading
import time
from pathlib import Path
from typing import Callable

from .config import Config
from .lean.repl import REPL_REL as REPL_BIN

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


def due_jobs(cfg: Config, done: dict, now: float | None = None) -> list[tuple[str, str, str, str]]:
    """The scheduler's jobs due at `now` and not yet `done`: (key, value to
    mark it done with, script, what). The scout's reading at each of
    `read_at`, once a day; the blog drafts and Claude Code's inbox
    (scripts/inbox_cc.sh) every half hour, on the hour and at half past."""
    t = time.localtime(now if now is not None else time.time())
    date, hm, hour = (time.strftime(f, t) for f in ("%Y-%m-%d", "%H:%M", "%Y-%m-%d %H"))
    out = [(f"read {at}", date, "scripts/daily_read.sh", f"the {at} reading")
           for at in cfg.read_at if hm >= at and done.get(f"read {at}") != date]
    # Every half hour (the user, 2026-10-28): hourly, a Codex session that
    # stopped at 15:47 left its deep items waiting until 16:30.
    half = f"{hour}:{'30' if t.tm_min >= 30 else '00'}"
    if done.get("inbox") != half:
        out.append(("inbox", half, "scripts/inbox_cc.sh", "the blog drafts and Claude Code's inbox"))
    if cfg.status_minutes > 0:
        slot = f"{hour}:{t.tm_min // cfg.status_minutes}"
        if done.get("status") != slot:
            out.append(("status", slot, "scripts/status_push.sh", "the status page"))
    if cfg.checks_hourly and t.tm_min >= 15 and done.get("checks") != hour:
        out.append(("checks", hour, "scripts/checks.sh", "the consistency checks"))
    if cfg.long_compute_parallel > 0:
        slot = f"{hour}:{t.tm_min // 10}"
        if done.get("jobs") != slot:
            out.append(("jobs", slot, "scripts/jobs.sh", "the long computations"))
    if cfg.reuse_sweep_hours > 0:
        slot = f"{date} {t.tm_hour // max(1, int(cfg.reuse_sweep_hours))}"
        if t.tm_min >= 40 and done.get("reuse") != slot:
            out.append(("reuse", slot, "scripts/reuse_sweep.sh",
                        "the reuse sweep: new proofs tried on similar statements"))
    if getattr(cfg, "repl_bundles", False) and t.tm_min >= 50 and done.get("bundles") != hour:
        out.append(("bundles", hour, "scripts/bundles.sh", "the REPL's preload bundles"))
    if getattr(cfg, "screen_per_hour", 0) > 0 and t.tm_min >= 5 and done.get("screen") != hour:
        out.append(("screen", hour, "scripts/screen.sh", "the screen of the open problems"))
    from .improve import due as improve_due
    week = improve_due(cfg, done, now)
    if week:
        out.append(("improve", week, "scripts/improve.sh",
                    "the improver: a candidate prover policy, benched against the current one"))
    if getattr(cfg, "followup_per_day", 0) > 0 and t.tm_min >= 20 and done.get("followup") != hour:
        from .kb.followup import next_due
        if next_due(cfg, now) is not None:
            out.append(("followup", hour, "scripts/followup.sh",
                        "a result's follow-up: its technique note and the questions it opens"))
    if getattr(cfg, "campaign_autopick", False) and done.get("campaign pick") != date:
        from .kb import Store
        from .kb.campaign import pick_due
        if pick_due(Store(cfg.db_path), cfg, now):
            out.append(("campaign pick", date, "scripts/campaign_pick.sh",
                        "the next campaigns' candidates"))
    return out


def propose_due(cfg: Config, day: str, state: Path, now: float | None = None) -> str:
    """Whether the proposing lane starts a session now: 'start ...', or why not."""
    from .kb import Store
    from .pitch import today_counts

    now = time.time() if now is None else now
    try:
        done = json.loads(state.read_text())
    except (OSError, ValueError):
        done = {}
    starts = done.get("starts", []) if done.get("day") == day else []
    log_dir = cfg.log_dir
    lock = log_dir / ".propose.lock"
    try:
        fd = os.open(lock, os.O_RDWR | os.O_CREAT, 0o644)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            fcntl.flock(fd, fcntl.LOCK_UN)
        except OSError:
            return "a session is at work"
        finally:
            os.close(fd)
    except OSError:
        pass
    if len(starts) >= cfg.propose_sessions:
        return f"the day's {cfg.propose_sessions} session(s) started"
    if starts and now - max(starts) < cfg.propose_gap_minutes * 60:
        return f"next session {cfg.propose_gap_minutes} min after the last"
    limited = log_dir / f".inbox-cc.limited.{cfg.propose_agent}"
    if limited.exists() and now - limited.stat().st_mtime < 3600:
        return f"{cfg.propose_agent} is at its usage limit"
    since = publish_time(day, cfg.daemon_publish) - 86400
    _, passed = today_counts(Store(cfg.db_path), cfg.propose_agent, since)
    if passed >= cfg.propose_max_candidates:
        return f"{passed} questions wait for review today"
    return f"start session {len(starts) + 1} of {cfg.propose_sessions}"


def propose_unstart(started: float, cfg: Config | None = None) -> bool:
    """A session that never got going (Codex out of credits or at capacity,
    exiting within minutes; scripts/propose.sh) does not count as one of the
    day's: its start, recorded a moment before `started`, is taken out of
    state/proposing.json. On 1 November both night sessions went so."""
    cfg = cfg or Config.load()
    state = cfg.db_path.parent / "proposing.json"
    try:
        done = json.loads(state.read_text())
    except (OSError, ValueError):
        return False
    starts = done.get("starts", [])
    keep = [t for t in starts if not started - 300 <= t <= started + 5]
    if len(keep) == len(starts):
        return False
    done["starts"] = keep
    tmp = state.with_suffix(".tmp")
    tmp.write_text(json.dumps(done, indent=1))
    tmp.replace(state)
    return True


SIGNALS_LOG = "daemon-signals.log"
_KILLERS = re.compile(r"\b(kill|pkill|killall)\b|\baftd\b.*\bdaemon\s+(stop|start)")


def _procs() -> dict[int, tuple[int, str, int, str]]:
    """pid -> (ppid, uid, seconds running, command line), from ps."""
    try:
        out = subprocess.run(["ps", "-eo", "pid=,ppid=,uid=,etimes=,args="],
                             capture_output=True, text=True, timeout=20).stdout
    except (OSError, subprocess.SubprocessError):
        return {}
    procs = {}
    for line in out.splitlines():
        f = line.split(None, 4)
        if len(f) == 5 and f[0].isdigit() and f[1].isdigit() and f[2].isdigit() and f[3].isdigit():
            procs[int(f[0])] = (int(f[1]), int(f[2]), int(f[3]), f[4])
    return procs


def _chain(procs: dict, pid: int) -> str:
    """A process and its ancestors, each with its user and command line."""
    out, seen = [], set()
    while pid in procs and pid not in seen and pid > 1:
        seen.add(pid)
        ppid, user, _, args = procs[pid]
        out.append(f"{pid} [uid {user}] {args[:160]}")
        pid = ppid
    return " <- ".join(out)


def who_signalled(log_dir: Path, lane: str, signum: int) -> None:
    """A lane was told to stop (on 2026-10-22 all four were, at 07:27, and
    nobody knew by whom). A handler does not learn the sender, so write down
    who could have been: a kill, pkill or `aftd daemon stop|start` running
    now, and every process of this user or root started in the last 15
    seconds that is not the lanes' own, each with its ancestors. In a thread: the handler returns at
    once."""
    t, me = time.strftime("%Y-%m-%d %H:%M:%S"), os.getpid()

    def snap() -> None:
        procs = _procs()
        lanes = {p for p, (_, _, _, a) in procs.items() if "aftd daemon run" in a}

        def ours(p: int) -> bool:  # a lane or something a lane started
            seen = set()
            while p in procs and p not in seen and p > 1:
                if p in lanes:
                    return True
                seen.add(p)
                p = procs[p][0]
            return False

        # Only root and this user can signal a lane; kernel threads never do.
        hits = [p for p, (_, uid, et, a) in procs.items()
                if p != me and uid in (0, os.getuid()) and not a.startswith("[")
                and "ps -eo" not in a and not ours(p)
                and (_KILLERS.search(a) or et <= 15)]
        # The likeliest first: a kill command, then this user's, then root's.
        # Forty udevd workers once filled the list before the sender.
        hits.sort(key=lambda p: (not _KILLERS.search(procs[p][3]), procs[p][1] == 0, procs[p][2]))
        lines = [f"{t} {lane} (pid {me}) got {signal.Signals(signum).name}; "
                 f"{len(hits)} candidate sender(s):"]
        lines += [f"  {_chain(procs, p)}" for p in hits[:40]] or ["  none seen (gone already)"]
        try:
            log_dir.mkdir(parents=True, exist_ok=True)
            with open(log_dir / SIGNALS_LOG, "a") as fh:
                fh.write("\n".join(lines) + "\n")
        except OSError:
            pass

    threading.Thread(target=snap, daemon=True).start()


def kill_orphan_repls(root: Path, min_age_s: int = 60) -> list[int]:
    """Kill Lean REPLs (`repl` and its `lake env` wrapper) under the AFTD
    checkouts next to `root` whose owner is gone. `ReplSession.stop` kills
    them, but a process killed outright (a CC session timed out, an `aftd`
    command SIGKILLed) never runs it, and the REPL lives on under init holding
    ~10-20 GB with nobody reading it. Only this user's REPLs: a manual
    `lake build` or another project's Lean is never touched."""
    procs, me = _procs(), os.getuid()
    base = str(Path(root).resolve().parent) + "/"

    def is_repl(pid: int) -> bool:
        argv = procs[pid][3].split()
        return bool(argv) and (argv[0].endswith(str(REPL_BIN)) or (
            argv[0].endswith("lake") and argv[1:3] == ["env", str(REPL_BIN)]))

    def cwd(pid: int) -> str:
        try:
            return os.readlink(f"/proc/{pid}/cwd") + "/"
        except OSError:
            return ""

    orphans = []
    for pid, (ppid, uid, age, _) in procs.items():
        if uid != me or age < min_age_s or not is_repl(pid) or not cwd(pid).startswith(base):
            continue
        # The first ancestor that is not part of the REPL itself: an owner,
        # or init (or a user-level subreaper) once the owner has died.
        while ppid in procs and is_repl(ppid):
            ppid = procs[ppid][0]
        if ppid <= 1 or ppid not in procs or "systemd --user" in procs[ppid][3]:
            orphans.append(pid)
    for pid in orphans:
        try:
            os.kill(pid, signal.SIGKILL)
        except OSError:
            pass
    return orphans


def _note_control(log_dir: Path, what: str) -> None:
    """`aftd daemon stop|start`: who ran it, from where."""
    procs = _procs()
    env = {k: os.environ[k] for k in ("SUDO_USER", "SSH_CONNECTION", "TMUX", "CLAUDECODE")
           if k in os.environ}
    try:
        log_dir.mkdir(parents=True, exist_ok=True)
        with open(log_dir / SIGNALS_LOG, "a") as fh:
            fh.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} `aftd daemon {what}` in "
                     f"{os.getcwd()} {env}: {_chain(procs, os.getpid())}\n")
    except OSError:
        pass


class Daemon:
    def __init__(self, cfg: Config, log: Callable[[str], None] | None = None,
                 lane: str = "gemini"):
        self.cfg = cfg
        # "main" is the gemini lane's old name: a process started by it still
        # execs itself with it. Its files keep the old, unsuffixed names, so a
        # day's spending survives the rename.
        self.lane = lane = "gemini" if lane == "main" else lane
        state = cfg.db_path.parent
        self.sfx = sfx = "" if lane == "gemini" else f"-{lane}"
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
        # A day's spending only grows. A lane that fails before `begin` loads
        # it saves a cost of 0, which wiped the day's $1.84 on 2026-11-06 (a
        # REPL that died while warming) and with it that much of the cap.
        d[day] = round(max(cost, float(d.get(day, 0.0))), 4)
        keep = sorted(d)[-30:]
        tmp = self.spent_path.with_suffix(".tmp")
        tmp.write_text(json.dumps({k: d[k] for k in keep}, indent=1))
        tmp.replace(self.spent_path)

    def lanes(self) -> list["Daemon"]:
        out = [Daemon(self.cfg, self.log, "scheduler")] if self.cfg.scheduler_lane else []
        out.append(Daemon(self.cfg, self.log, "gemini"))
        if self.cfg.deepseek_lane:
            out.append(Daemon(self.cfg, self.log, "deepseek"))
        if self.cfg.formalize_lane:
            out.append(Daemon(self.cfg, self.log, "formalize"))
        if self.cfg.proposing_lane:
            out.append(Daemon(self.cfg, self.log, "proposing"))
        return out

    def cap(self) -> float:
        """This lane's spending cap per day."""
        return {"deepseek": self.cfg.deepseek_cost_usd, "formalize": self.cfg.formalize_cost_usd,
                "scheduler": 0.0, "proposing": 0.0}.get(self.lane, self.cfg.daemon_cost_usd)

    def ensure(self) -> str:
        out = "; ".join(f"{d.lane}: {d.ensure_one()}" for d in self.lanes())
        if killed := kill_orphan_repls(self.cfg.root):
            out += f"; killed {len(killed)} orphaned Lean REPL process(es): {killed}"
        return out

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
        _note_control(self.cfg.log_dir, "stop")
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
        if self.off_path.exists():
            _note_control(self.cfg.log_dir, "start")
        self.off_path.unlink(missing_ok=True)
        return self.ensure()

    def shared_cores(self, day: str, wait_s: float = 180.0) -> list[int] | None:
        """The other lane's cores, so AFTD stays within daemon_cores: a lane
        that restarts alone joins the one still running. Only a record for
        `day` written by a live process counts (after a publish both lanes
        execv with their pids unchanged). The second lane waits up to `wait_s`
        for the main lane's when both start together; the main lane does not
        wait."""
        end = time.time() + (0 if self.lane == "gemini" else wait_s)
        for other in self.lanes():
            if other.lane in (self.lane, "scheduler"):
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
        from . import orchestrator
        orchestrator.on_signal = lambda signum: who_signalled(cfg.log_dir, self.lane, signum)
        if self.lane == "scheduler":
            return self.schedule(day, due, fh)
        if self.lane == "proposing":
            return self.propose(day, due, fh)
        if isinstance(cfg.repl_bundles, (list, tuple)):  # the lanes that use them
            cfg.repl_bundles = self.lane in cfg.repl_bundles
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
            cfg.deepseek_off_peak_only = True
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
                    from .lean.repl import stop_idle_sessions
                    stop_idle_sessions(log)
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
                if ((d.report.formalized, d.report.results_stated) == before and not posed
                        and not cfg.proposing_lane):
                    # The queue is dry: the day's questions from the knowledge
                    # base, pitched for Claude Code's review. With a proposing
                    # lane, questions are its work.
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
            steps = [begin, *([] if cfg.scheduler_lane else [d.rebalance]),
                     *([] if cfg.formalize_lane else [d.formalize]), loop]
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
        if (self.lane == "gemini" and not cfg.scheduler_lane
                and not os.environ.get("AFTD_DAEMON_NO_PUBLISH")):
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
        os.execv(sys.executable, self._argv())
        return 0  # not reached

    def schedule(self, day: str, due: float, fh) -> int:
        """The scheduler lane: no model and no Lean, only the day's clock, so
        nothing a prover does can hold it up. Once a day it puts the day's
        research in Claude Code's inbox (daily.day_items); at each of
        `read_at` it starts the scout's reading; every half hour, the
        blog drafts and Claude Code's sessions (scripts/inbox_cc.sh); at
        `daemon_publish` the publication, in a process of its own. Then it
        starts again as a fresh process, with the day's code. What it did is
        kept in state/scheduler.json, so a restart repeats nothing."""
        cfg, log = self.cfg, self.log
        try:
            os.setpriority(os.PRIO_PROCESS, 0, 19)
        except OSError:
            pass
        os.environ["AFTD_DAY"] = day
        os.environ[ENV] = "1"
        self.info_path.write_text(json.dumps({
            "pid": os.getpid(), "day": day, "started": time.time(), "publish_at": due,
            "lane": self.lane}, indent=1))
        log(f"daemon: pid {os.getpid()}, day {day}, publish at "
            f"{time.strftime('%Y-%m-%d %H:%M', time.localtime(due))}, lane scheduler")
        stop = {"why": ""}
        def on_term(signum, frame) -> None:
            who_signalled(cfg.log_dir, self.lane, signum)
            stop.update(why="stop requested")

        signal.signal(signal.SIGTERM, on_term)
        state = cfg.db_path.parent / "scheduler.json"
        try:
            done = json.loads(state.read_text())
        except (OSError, ValueError):
            # First start: what was due earlier today is not done again.
            today = time.strftime("%Y-%m-%d")
            done = {f"read {at}": today for at in cfg.read_at
                    if time.strftime("%H:%M") >= at}

        def mark(key: str, value: str) -> None:
            done[key] = value
            tmp = state.with_suffix(".tmp")
            tmp.write_text(json.dumps(done, indent=1))
            tmp.replace(state)

        env = self._job_env(day)

        def spawn(script: str, what: str, quiet: bool = False) -> None:
            with open(cfg.log_dir / "daily.cron.log", "a") as out:
                subprocess.call(["setsid", "-f", "zsh", script], cwd=cfg.root, env=env,
                                stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT)
            if not quiet:  # the status page, every few minutes, is not news
                log(f"scheduler: {what} started ({script})")

        if done.get("items") != day:
            from .daily import day_items
            from .kb import Store
            try:
                day_items(Store(cfg.db_path), cfg, day, log)
                mark("items", day)
            except Exception as e:  # noqa: BLE001 -- tried again at the next start
                log(f"scheduler: the day's items failed: {type(e).__name__}: {e}")
        while not stop["why"] and not self.off_path.exists() and time.time() < due:
            for key, value, script, what in due_jobs(cfg, done):
                mark(key, value)
                spawn(script, what, quiet=key == "status")
            time.sleep(max(0.0, min(30.0, due - time.time())))
        if stop["why"] or self.off_path.exists():
            log(f"daemon: stopped ({stop['why'] or 'stop requested'})")
            return 0
        if not os.environ.get("AFTD_DAEMON_NO_PUBLISH"):
            self.publish(day)
        log("daemon: starting afresh")
        fh.flush()
        os.execv(sys.executable, self._argv())
        return 0  # not reached

    def propose(self, day: str, due: float, fh) -> int:
        """The proposing lane: no model of its own and no Lean. It starts a
        session of `propose_agent` (scripts/propose.sh) when one is due -- at
        most `propose_sessions` a day, `propose_gap_minutes` after the last
        started, none while one runs or the agent is at its usage limit, none
        once the day's questions for review are in -- and the session raises
        questions through `aftd candidates pitch`. The sessions run in their
        own processes, so a restart of the lane leaves them be. What it
        started is kept in state/proposing.json."""
        cfg, log = self.cfg, self.log
        try:
            os.setpriority(os.PRIO_PROCESS, 0, 19)
        except OSError:
            pass
        os.environ["AFTD_DAY"] = day
        os.environ[ENV] = "1"
        self.info_path.write_text(json.dumps({
            "pid": os.getpid(), "day": day, "started": time.time(), "publish_at": due,
            "lane": self.lane}, indent=1))
        log(f"daemon: pid {os.getpid()}, day {day}, publish at "
            f"{time.strftime('%Y-%m-%d %H:%M', time.localtime(due))}, lane proposing "
            f"({cfg.propose_agent}, {cfg.propose_sessions} session(s) a day)")
        stop = {"why": ""}

        def on_term(signum, frame) -> None:
            who_signalled(cfg.log_dir, self.lane, signum)
            stop.update(why="stop requested")

        signal.signal(signal.SIGTERM, on_term)
        state = cfg.db_path.parent / "proposing.json"
        env = self._job_env(day)
        said = ""
        while not stop["why"] and not self.off_path.exists() and time.time() < due:
            why = propose_due(cfg, day, state)
            if why.startswith("start"):
                try:
                    done = json.loads(state.read_text())
                except (OSError, ValueError):
                    done = {}
                if done.get("day") != day:
                    done = {"day": day, "starts": []}
                done["starts"].append(time.time())
                tmp = state.with_suffix(".tmp")
                tmp.write_text(json.dumps(done, indent=1))
                tmp.replace(state)
                with open(cfg.log_dir / "daily.cron.log", "a") as out:
                    subprocess.call(["setsid", "-f", "zsh", "scripts/propose.sh"], cwd=cfg.root,
                                    env=env, stdin=subprocess.DEVNULL, stdout=out,
                                    stderr=subprocess.STDOUT)
                log(f"proposing: {why} (scripts/propose.sh)")
            elif why != said:
                log(f"proposing: {why}")
            said = why
            time.sleep(max(0.0, min(60.0, due - time.time())))
        if stop["why"] or self.off_path.exists():
            log(f"daemon: stopped ({stop['why'] or 'stop requested'})")
            return 0
        log("daemon: starting afresh")
        fh.flush()
        os.execv(sys.executable, self._argv())
        return 0  # not reached

    def _argv(self) -> list[str]:
        """This lane again, with the same config (`--config` kept)."""
        cfg_args = []
        if "--config" in sys.argv:
            i = sys.argv.index("--config")
            cfg_args = sys.argv[i:i + 2]
        return [sys.executable, "-m", "aftd", *cfg_args, "daemon", "run", "--lane", self.lane]

    def _job_env(self, day: str) -> dict:
        """The environment of the jobs the daemon starts: its own Python (under
        cron, `python3` on PATH is the system's), and `cc_env` -- where Claude
        Code is and keeps its login."""
        env = dict(os.environ, AFTD_DAY=day, **{ENV: "1"}, **(self.cfg.cc_env or {}))
        env.setdefault("AFTD_PYTHON", sys.executable)
        env["PATH"] = f"{Path(sys.executable).parent}:{env.get('PATH', '')}"
        return env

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
        env = self._job_env(day)
        # publish, weekly, then explain (an hour or two on a day with many
        # proofs), one after another, on the daemon's cores and priority.
        job = "".join(
            f'echo "=== $(date \'+%Y-%m-%d %H:%M:%S\') step {step} (daemon)"; '
            f'zsh scripts/daily.sh --step {step}; echo "driver: step {step} exited $?"; '
            for step in ("publish", "weekly", "explain"))
        # Then the frontier's sessions, which inbox_cc.sh holds off while these
        # run: at its half past they were still running on 27 October, and the
        # inbox waited until 22:30 with the explanations done at 21:32.
        job += ('echo "=== $(date \'+%Y-%m-%d %H:%M:%S\') the frontier\'s inbox, after the release"; '
                "setsid -f zsh scripts/inbox_cc.sh </dev/null >>logs/daily.cron.log 2>&1")
        with open(self.cfg.log_dir / "daily.log", "a") as out:
            subprocess.call(["setsid", "-f", "zsh", "-c", job], cwd=self.cfg.root, env=env,
                            stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT)
        self.log("daemon: the publish started in its own process (publish, weekly, explain)")


def daemon_owns(phase: str, cfg: Config) -> bool:
    """Whether a step must leave `phase` to a running daemon."""
    if os.environ.get(ENV) or phase not in ("prove", "publish", "explain", "weekly", "machine", "all"):
        return False
    return Daemon(cfg).running()
