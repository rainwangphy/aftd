"""What the agent is doing now, for the site's status page.

`aftd live --out FILE` writes a small JSON file that the scheduler lane pushes
to the public repository's `status` branch every few minutes
(scripts/status_push.sh); the page reads it in the reader's browser. It is
operational, not a result: it never names a declaration (the site names only
verified ones, and those only once the day is released), nor a cost.

Each lane is one of: `working`, `waiting` (alive, with nothing it may do now:
peak hours, its budget spent, nothing ready), `stopped`, or `off` (the frontier
agent outside its hours).
"""

from __future__ import annotations

import json
import re
import subprocess
import time
from pathlib import Path

from .config import Config

# The lanes, in the order the page shows them, with what each is for.
ROLES = {
    "scheduler": ("Scheduler", "Keeps the clock and runs no model: starts the readings, "
                  "the frontier agent's sessions and the daily release."),
    "gemini": ("Proving lane", "Proves the statements waiting in the prove queue, most "
               "valuable first, all day; splits what fails into lemmas."),
    "formalize": ("Formalizing lane", "States the open problems and results of new papers "
                  "in Lean, behind the faithfulness and Lean checks."),
    "deepseek": ("Off-peak lane", "Proves like the proving lane, at night and in other "
                 "off-peak hours, when its provider is cheaper."),
}

_TIME = re.compile(r"^(\d\d:\d\d:\d\d) (.*)$")


def _last_line(path: Path) -> tuple[float, str]:
    """The last timestamped line of a lane's log: (when, text)."""
    try:
        with open(path, "rb") as fh:
            fh.seek(0, 2)
            fh.seek(max(0, fh.tell() - 16384))
            lines = fh.read().decode("utf-8", "replace").splitlines()
    except OSError:
        return 0.0, ""
    day = path.stem.rsplit("-", 3)[-3:]
    for line in reversed(lines):
        m = _TIME.match(line)
        if m:
            try:
                t = time.mktime(time.strptime("-".join(day) + " " + m.group(1), "%Y-%m-%d %H:%M:%S"))
            except ValueError:
                t = 0.0
            return t, m.group(2).strip()
    return 0.0, ""


def describe(text: str) -> tuple[str, str]:
    """A log line as (state, plain words), without any declaration's name."""
    t = text
    if "peak hours" in t and "idle" in t:
        return "waiting", "Waiting for the provider's off-peak hours."
    if "cost cap" in t or "budget" in t and "idle" in t:
        return "waiting", "Today's budget is spent; it resumes after the release."
    if "nothing to prove" in t or "nothing ready" in t:
        return "waiting", "Nothing ready to prove; it checks again shortly."
    m = re.search(r"prover -> \S+\s+\(attempt (\d+), topic ([\w-]+)", t)
    if m:
        return "working", f"Proving a statement in {m.group(2).replace('_', ' ')}."
    if "proposer -> formalize PR-" in t:
        return "working", "Stating a result from a recent paper in Lean."
    if "proposer -> formalize" in t:
        return "working", "Stating an open problem from a recent paper in Lean."
    if "manager" in t or "decompos" in t:
        return "working", "Splitting a hard statement into lemmas."
    if t.startswith("repl:") or "warming" in t or "Mathlib" in t:
        return "working", "Starting Lean."
    if "PROVED" in t:
        return "working", "Just proved a statement; taking the next."
    if "scheduler:" in t:
        return "working", "Keeping the clock."
    return "working", "Working."


def _pgrep(pattern: str) -> int:
    try:
        out = subprocess.run(["pgrep", "-fc", pattern], capture_output=True, text=True,
                             timeout=10).stdout.strip()
        return int(out or 0)
    except (OSError, ValueError, subprocess.SubprocessError):
        return 0


def snapshot(cfg: Config, now: float | None = None) -> dict:
    from .daemon import Daemon, window_day
    from .kb import Store
    from .kb.inbox import Inbox, in_hours

    now = time.time() if now is None else now
    day = window_day(now, cfg.daemon_publish)
    lanes = []
    for d in Daemon(cfg, log=lambda m: None).lanes():
        name, role = ROLES.get(d.lane, (d.lane, ""))
        when, text = _last_line(cfg.log_dir / f"daemon{d.sfx}-{day}.log")
        if not d.running():
            state, doing = "stopped", "Not running; it is restarted within five minutes."
        else:
            state, doing = describe(text)
            if d.lane == "scheduler":
                state, doing = "working", "Keeping the clock."
        lanes.append({"id": d.lane, "name": name, "role": role, "state": state,
                      "doing": doing, "last": round(when) if when else None})

    store = Store(cfg.db_path)
    conn = store.conn
    row = conn.execute("SELECT payload FROM events WHERE agent='daily' AND kind='daily_start'"
                       " ORDER BY id DESC LIMIT 1").fetchone()
    t0 = json.loads(row[0]).get("t0", now - 86400) if row else now - 86400
    sessions = _pgrep("^[^ ]*claude -p You are Claude Code in the AFTD")  # not its `timeout` wrapper
    inbox = Inbox(store)
    waiting = len(inbox.items())
    if sessions:
        cc_state, cc_doing = "working", (f"{sessions} session(s) working the inbox, "
                                         "most valuable item first.")
    elif not cfg.claude_code:
        cc_state, cc_doing = "off", "Switched off; the cheap lanes do everything."
    elif in_hours(cfg.cc_hours, now):
        cc_state, cc_doing = "waiting", "In its hours; a session starts when enough is waiting."
    else:
        cc_state, cc_doing = "off", f"Outside its hours ({cfg.cc_hours}); only an urgent review starts a session."
    lanes.append({"id": "frontier", "name": "Frontier agent",
                  "role": "Claude, run from Claude Code: works only what the lanes hand up as "
                          "too hard, the reviews and the day's research questions.",
                  "state": cc_state, "doing": cc_doing, "last": None})

    reading = _pgrep("^zsh scripts/daily_read.sh")
    releasing = _pgrep("^zsh scripts/daily.sh --step (publish|weekly|explain)")
    def q(sql: str, *a) -> int:
        try:
            return conn.execute(sql, a).fetchone()[0]
        except Exception:  # noqa: BLE001 -- a table this database has not made yet
            return 0

    today = {
        "proved": q("SELECT COUNT(*) FROM nodes WHERE status='proved' AND updated_at >= ?", t0),
        "stated": q("SELECT COUNT(*) FROM nodes WHERE created_at >= ?", t0),
        "problems": q("SELECT COUNT(*) FROM open_problems WHERE found_at >= ?", t0),
        "results": q("SELECT COUNT(*) FROM paper_results WHERE found_at >= ?", t0),
        "handed_up": q("SELECT COUNT(*) FROM inbox WHERE created_at >= ?", t0),
        "closed": q("SELECT COUNT(*) FROM inbox WHERE closed_at >= ?", t0),
        "inbox_waiting": waiting,
    }
    hm = time.strftime("%H:%M", time.localtime(now))
    sched = [{"at": at, "what": "Reading the day's new papers",
              "state": "running" if reading and hm >= at else ("done" if hm >= at else "next")}
             for at in cfg.read_at]
    a, _, b = cfg.cc_hours.partition("-")
    sched.append({"at": f"{a}–{b}", "what": "The frontier agent's sessions",
                  "state": "running" if sessions else ("done" if hm >= b else "next")})
    pub = cfg.daemon_publish
    sched.append({"at": pub, "what": "The daily release: news, site, explanations",
                  "state": "running" if releasing else "next"})
    sched.sort(key=lambda x: x["at"])
    return {"generated": round(now), "timezone": "Asia/Shanghai (UTC+8)", "day": day,
            "lanes": lanes, "today": today, "schedule": sched}
