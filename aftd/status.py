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
    "scheduler": ("Scheduler", "Keeps the clock, no model: readings, sessions, release."),
    "gemini": ("Proving", "Proves the most valuable ready statement; splits failures."),
    "formalize": ("Formalizing", "States new papers' problems and results in Lean."),
    "deepseek": ("Off-peak proving", "Proves in the provider's cheaper hours."),
    "proposing": ("Proposing", "Starts the sessions that raise AFTD's own questions."),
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
    if t.startswith("proposing:"):
        # The proposing lane's lines (daemon.propose_due): only a session
        # started or at work is work; the rest is waiting for one.
        if "start session" in t or "session is at work" in t:
            return "working", "A session is raising questions"
        if "session(s) started" in t:
            return "waiting", "Today's sessions are done"
        if "after the last" in t:
            return "waiting", "Waiting for the next session"
        if "usage limit" in t:
            return "waiting", "The agent is at its usage limit"
        if "wait for review" in t:
            return "waiting", "Today's questions wait for review"
    if "peak hours" in t and "idle" in t:
        return "waiting", "Waiting for off-peak hours"
    if "cost cap" in t or "budget" in t and "idle" in t:
        return "waiting", "Budget spent until the release"
    if "nothing to prove" in t or "nothing ready" in t:
        return "waiting", "Nothing ready to prove"
    m = re.search(r"prover -> \S+\s+\(attempt (\d+), topic ([\w-]+)", t)
    if m:
        return "working", f"Proving: {m.group(2).replace('_', ' ')}"
    if "proposer -> formalize PR-" in t:
        return "working", "Stating a paper's result"
    if "proposer -> formalize" in t:
        return "working", "Stating a paper's open problem"
    if "manager" in t or "decompos" in t:
        return "working", "Splitting a hard statement"
    if t.startswith("repl:") or "warming" in t or "Mathlib" in t:
        return "working", "Starting Lean"
    if "PROVED" in t:
        return "working", "Proved one; taking the next"
    if "scheduler:" in t:
        return "working", "Keeping the clock"
    return "working", "Working"


def _points(path: Path, start: float, pub: str) -> list[tuple[float, str]]:
    """A lane's log as (time, text). A day's file runs from the day before's
    release time (`pub`) to its own: the first line is of the day before if it
    is at or after `pub`, and each time the clock goes back the date moves on.
    So a lane busy past the release, still writing to its old file, is dated
    right: 19:54 then 20:10 is the same evening, not the evening before."""
    try:
        lines = path.read_text(errors="replace").splitlines()
    except OSError:
        return []
    out, date, last = [], None, ""
    for line in lines:
        m = _TIME.match(line)
        if not m:
            continue
        hms = m.group(1)
        if date is None:
            date = start if hms[:5] >= pub else start + 86400
        elif hms < last:
            date += 86400
        last = hms
        try:
            out.append((time.mktime(time.strptime(
                f"{time.strftime('%Y-%m-%d', time.localtime(date))} {hms}", "%Y-%m-%d %H:%M:%S")),
                m.group(2).strip()))
        except ValueError:
            pass
    return out


def _track(points: list[tuple[float, str]], start: float, now: float,
           running: bool) -> list[list]:
    """Segments [from, to, state] in minutes since the day began: each log
    line's state lasts until the next line."""
    segs: list[list] = []
    for i, (t, text) in enumerate(points):
        if "daemon: stopped" in text:
            state = "stopped"
        elif "daemon: pid" in text or "scheduler:" in text:
            state = "working"
        else:
            state = describe(text)[0]
        end = points[i + 1][0] if i + 1 < len(points) else now
        if i + 1 == len(points) and not running:
            state = "stopped"
        a, b = max(0.0, (t - start) / 60), max(0.0, (end - start) / 60)
        if b <= a:
            continue
        if segs and segs[-1][2] == state and a - segs[-1][1] < 1:
            segs[-1][1] = round(b, 1)
        else:
            segs.append([round(a, 1), round(b, 1), state])
    return segs


def _frontier_track(cfg: Config, start: float, now: float) -> list[list]:
    """The frontier agent: working while a session runs (from its log), else
    waiting in its hours and off outside them, in five-minute steps."""
    from .kb.inbox import agent_hours, in_hours

    # Each session from its start line to its exit line, paired by slot: on 16
    # December the exit of one begun ten hours before, its start out of the
    # window read, was counted against another still running. Without an exit
    # line (killed) it ends where the slot's next begins, or at its time limit.
    cap = {"Claude Code": cfg.cc_session_minutes, "Codex": cfg.codex_session_minutes}
    cap = {k: (v + 20) * 60 for k, v in cap.items()}  # inbox_cc.sh: 15 min over, 5 to kill
    marks = []
    for k in range(-1, 2):
        date = time.strftime("%Y-%m-%d", time.localtime(start + 86400 * k))
        try:
            text = (cfg.log_dir / f"inbox-cc-{date}.log").read_text(errors="replace")
        except OSError:
            continue
        for m in re.finditer(r"^=== (\S+ \S+) (Claude Code|Codex) session (\d+)( exited)?", text, re.M):
            at = time.mktime(time.strptime(m.group(1), "%Y-%m-%d %H:%M:%S"))
            if at <= now:
                marks.append((at, not m.group(4), m.group(2), m.group(3)))
    marks.sort()  # an exit before a start of the same second
    runs: list[list[float]] = []
    open_: dict[str, list[float]] = {}
    for at, begins, agent, slot in marks:
        if run := open_.pop(slot, None):
            run[1] = min(run[1], at)
        if begins:
            open_[slot] = [at, at + cap[agent]]
            runs.append(open_[slot])
    segs: list[list] = []
    t = start
    while t < now:
        end = min(t + 300, now)
        if any(x <= end < y for x, y in runs):
            state = "working"
        else:
            state = ("waiting" if any(in_hours(agent_hours(cfg, a), t) for a in cfg.cc_agents)
                     else "off")
        a, b = (t - start) / 60, (end - start) / 60
        if segs and segs[-1][2] == state:
            segs[-1][1] = round(b, 1)
        else:
            segs.append([round(a, 1), round(b, 1), state])
        t += 300
    return segs


_STEP_PROC = {"read": "^zsh scripts/daily.sh --step read",
              "publish": "^zsh scripts/daily.sh --step (publish|weekly|explain)"}


# The publishes to the site that went through after the release's own: by
# hand (or by Claude Code repairing a failed one: daily.py
# record_hand_publish), timed by its header; and the explanations' publish,
# timed by its step's exit line.
_HAND_OK = re.compile(r"^=== (\S+ \S+) publish by hand[^\n]*\ndaily: publish ok$", re.M)
_EXPLAIN = re.compile(r"^=== \S+ \S+ step explain$(.*?)^driver: step explain exited \d+ at (\S+ \S+)$",
                      re.M | re.S)


def _runs(cfg: Config, start: float, now: float) -> list[dict]:
    """The readings and releases begun since `start` (daily.log), each with
    its state: `running`, `done` or `failed` (by its exit line, which carries
    the time it ended), or `stopped` (no exit line and no process: killed).
    A release that failed is followed by a point (`point`, `done`) where the
    day's results first reached the site after all, if they did."""
    try:
        text = (cfg.log_dir / "daily.log").read_text(errors="replace")[-400000:]
    except OSError:
        text = ""
    ts = lambda s: time.mktime(time.strptime(s, "%Y-%m-%d %H:%M:%S"))  # noqa: E731
    runs, open_ = [], {"read": [], "publish": []}
    for m in re.finditer(r"^=== (\S+ \S+) step (read|publish)$"
                         r"|^driver: step (read|publish) exited (\d+)(?: at (\S+ \S+))?", text, re.M):
        if m.group(1):
            r = {"step": m.group(2), "start": ts(m.group(1)), "at": m.start()}
            open_[m.group(2)].append(r)
            runs.append(r)
        elif q := open_[m.group(3)]:
            # Readings queue on one lock (scripts/daily.sh), so an exit ends the
            # oldest still open: on 30 October a reading begun at 12:38 waited
            # for the 10:30 one, and was drawn as the one that ended. A release
            # ends the newest, and the driver's echo of its exit finds none.
            if m.group(3) == "read":
                r = q.pop(0)
            else:
                r = q.pop()
                q.clear()
            r["rc"], r["end"] = int(m.group(4)), ts(m.group(5)) if m.group(5) else None
            r["upto"] = m.end()
    # A release that failed stays failed where it ran, and the first publish
    # after it that went through is marked at its own time: the day's results
    # reached the site then. Later publishes, small repairs, are not marked
    # (the user, 2026-10-28: the 20:00 release had been redrawn as done, and
    # the 21:44 publish that got the day out did not show).
    oks = sorted([ts(m.group(1)) for m in _HAND_OK.finditer(text)]
                 + [ts(m.group(2)) for m in _EXPLAIN.finditer(text)
                    if re.search(r"^daily: publish ok$", m.group(1), re.M)])
    releases = sorted((r for r in runs if r["step"] == "publish"), key=lambda r: r["start"])
    for i, r in enumerate(releases):
        # Went out itself, or still going: nothing to mark. Killed (no exit
        # line, no process) counts as failed.
        if r.get("rc") == 0 or ("rc" not in r and _pgrep(_STEP_PROC["publish"])):
            continue
        nxt = releases[i + 1]["start"] if i + 1 < len(releases) else float("inf")
        t = next((t for t in oks if r["start"] <= t < nxt), None)
        if t is not None:
            runs.append({"step": "publish", "start": t, "end": t, "point": True, "rc": 0})
    runs.sort(key=lambda r: r["start"])
    out = []
    for r in runs:
        if not start <= r["start"] <= now:
            continue
        if "rc" in r:
            r["state"] = "done" if r["rc"] == 0 else "failed"
        else:
            r["state"] = "running" if _pgrep(_STEP_PROC[r["step"]]) else "stopped"
        out.append(r)
    return out


READ_GRACE = 600  # seconds after its slot before a reading not begun is late


def _events(cfg: Config, start: float, now: float, runs: list[dict]) -> list[dict]:
    """The readings and the release: those begun (from `runs`, with their
    state and end), the readings due that never began, and those still to
    come today."""
    mins = lambda t: round((t - start) / 60, 1)  # noqa: E731
    out = [{"min": mins(r["start"]), "kind": r["step"], "state": r["state"],
            "end": mins(r["end"]) if r.get("end") else None,
            "label": "reading" if r["step"] == "read" else "release",
            **({"point": True} if r.get("point") else {})} for r in runs]
    day = time.strftime("%Y-%m-%d", time.localtime(start + 86400))
    slots = [time.mktime(time.strptime(f"{day} {at}", "%Y-%m-%d %H:%M")) for at in cfg.read_at]
    for i, t in enumerate(slots):
        nxt = slots[i + 1] if i + 1 < len(slots) else start + 86400
        if any(r["step"] == "read" and t - 120 <= r["start"] < nxt for r in runs):
            continue
        # Due until the grace is over: the push at 10:30:02 on 26 October
        # drew the reading that began at 10:30:03 as not begun, in red.
        if t + READ_GRACE > now:
            out.append({"min": mins(t), "kind": "next", "label": "reading"})
        else:
            out.append({"min": mins(t), "kind": "read", "state": "late", "end": None,
                        "label": "reading"})
    out.append({"min": 1440, "kind": "next", "label": "release"})
    return out


_FRONTIER = {"claude": "Claude", "codex": "Codex"}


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
    from .kb.inbox import Inbox, agent_hours, in_hours

    now = time.time() if now is None else now
    day = window_day(now, cfg.daemon_publish)
    from .daemon import publish_time
    end = publish_time(day, cfg.daemon_publish)
    start = end - 86400
    lanes = []
    for d in Daemon(cfg, log=lambda m: None).lanes():
        name, role = ROLES.get(d.lane, (d.lane, ""))
        # A lane still at work at the release writes to the day before's file
        # until it starts afresh: read that file's part past the release too.
        path = cfg.log_dir / f"daemon{d.sfx}-{day}.log"
        before = cfg.log_dir / f"daemon{d.sfx}-{window_day(start - 60, cfg.daemon_publish)}.log"
        when, text = _last_line(path)
        if not text:
            when, text = _last_line(before)
        if not d.running():
            state, doing = "stopped", "Not running; restarts within 5 min"
        else:
            state, doing = describe(text)
            if d.lane == "scheduler":
                state, doing = "working", "Keeping the clock"
        # ... and its last line before the release: what it was doing as the day began.
        prior = _points(before, start - 86400, cfg.daemon_publish)
        points = [x for x in prior if x[0] < start][-1:] + [x for x in prior if x[0] >= start]
        track = _track(points + _points(path, start, cfg.daemon_publish), start, now, d.running())
        lanes.append({"id": d.lane, "name": name, "role": role, "state": state,
                      "doing": doing, "last": round(when) if when else None, "track": track})

    store = Store(cfg.db_path)
    conn = store.conn
    row = conn.execute("SELECT payload FROM events WHERE agent='daily' AND kind='daily_start'"
                       " ORDER BY id DESC LIMIT 1").fetchone()
    start_ev = json.loads(row[0]) if row else {}
    t0 = start_ev.get("t0", now - 86400)
    # Not their `timeout` wrappers: the agent's own process. Codex may take
    # options before `exec` (`codex --search exec`).
    n_codex = _pgrep("^[^ ]*codex (-[^ ]+ )*exec .*You are Codex in the AFTD")
    n_claude = _pgrep("^[^ ]*claude -p You are Claude Code in the AFTD")
    sessions = n_codex + n_claude
    inbox = Inbox(store)
    from .kb.inbox import resolution
    waiting = sum(1 for it in inbox.items() if not resolution(store, it.kind, it.ref))
    if sessions:
        cc_state, cc_doing = "working", f"{n_codex} Codex, {n_claude} Claude Code"
    elif not cfg.claude_code:
        cc_state, cc_doing = "off", "Switched off"
    elif any(in_hours(agent_hours(cfg, a), now) for a in cfg.cc_agents):
        cc_state, cc_doing = "waiting", "In its hours; waiting for work"
    else:
        cc_state, cc_doing = "off", f"Off until {cfg.cc_hours.partition('-')[0]}"
    lanes.append({"id": "frontier", "name": "Frontier agent",
                  "role": ("Codex: what the lanes hand up, reviews, new questions. "
                           "Claude Code: checks the results rated top."
                           if cfg.claude_checks_only and not cfg.claude_deep else
                           f"{' / '.join(_FRONTIER.get(a, a) for a in dict.fromkeys(cfg.cc_agents))}: what the lanes hand up, reviews, new questions."),
                  "state": cc_state, "doing": cc_doing, "last": None,
                  "track": _frontier_track(cfg, start, now)})

    runs = _runs(cfg, start, now)
    events = _events(cfg, start, now, runs)
    releasing = _pgrep(_STEP_PROC["publish"])
    def q(sql: str, *a) -> int:
        try:
            return conn.execute(sql, a).fetchone()[0]
        except Exception:  # noqa: BLE001 -- a table this database has not made yet
            return 0

    # Stated and proved as the day's News entry counts them (kb/day.py), so
    # the page's numbers at the release are the entry's; what else Lean
    # accepted is counted beside them.
    # No try: a count that fails stops the push, and `aftd check` reports the
    # page stale, where a zero would pass for a quiet day.
    from .kb import day as kbday
    made = (kbday.counts(store, start_ev.get("day", day), t0, start_ev["seq0"])
            if "seq0" in start_ev else {})
    today = {
        **{k: made.get(k, 0) for k in ("proved", "proved_other", "stated", "stated_other")},
        # Research-level results: one per blog post approved since the day
        # began, however many theorems it holds (kb/research.py results_count).
        "research": q("SELECT COUNT(DISTINCT COALESCE(json_extract(meta, '$.blog'), name)) "
                      "FROM nodes WHERE "
                      "CAST(json_extract(meta, '$.blog_approved') AS REAL) >= ?", t0),
        # Questions of AFTD's own adopted onto the list (origin proposed): the
        # proposing lane pitches them, the Referee adopts them. The News entry's
        # "new question(s) of AFTD's own were adopted".
        "research_tiers": _research_tiers(conn, t0),
        "adopted": q("SELECT COUNT(*) FROM open_problems WHERE found_at >= ? AND origin = 'proposed'", t0),
        # Listed: the open problems papers pose.
        "problems": q("SELECT COUNT(*) FROM open_problems WHERE found_at >= ? AND origin = 'stated'", t0),
        "results": q("SELECT COUNT(*) FROM paper_results WHERE found_at >= ?", t0),
        "handed_up": q("SELECT COUNT(*) FROM inbox WHERE created_at >= ?", t0),
        "closed": q("SELECT COUNT(*) FROM inbox WHERE closed_at >= ?", t0),
        "inbox_waiting": waiting,
    }
    hm = time.strftime("%H:%M", time.localtime(now))
    # Each reading's slot by its own run: begun, ended (when), failed, or not begun.
    reads = sorted((e for e in events if e["kind"] == "read"), key=lambda e: e["min"])
    clock = lambda m: time.strftime("%H:%M", time.localtime(start + m * 60))  # noqa: E731
    sched = []
    for i, at in enumerate(cfg.read_at):
        t = round((time.mktime(time.strptime(f"{day} {at}", "%Y-%m-%d %H:%M")) - start) / 60)
        nxt = (round((time.mktime(time.strptime(f"{day} {cfg.read_at[i + 1]}", "%Y-%m-%d %H:%M"))
                      - start) / 60) if i + 1 < len(cfg.read_at) else 1440)
        e = next((e for e in reads if t - 2 <= e["min"] < nxt), None)
        sched.append({"at": at, "what": "Reading the day's new papers",
                      "state": e["state"] if e else (
                          "late" if now >= start + t * 60 + READ_GRACE else "next"),
                      "began": clock(e["min"]) if e and e["state"] != "late" else None,
                      "ended": clock(e["end"]) if e and e["end"] is not None else None})
    # The frontier's hours: an agent on all day (Codex, by default) leaves no
    # window to show; else Claude Code's.
    all_day = any(agent_hours(cfg, ag) == "always" for ag in cfg.cc_agents)
    a, _, b = ("", "", "") if all_day else cfg.cc_hours.partition("-")
    sched.append({"at": "All day" if all_day else f"{a}–{b}", "what": "The frontier agent's sessions",
                  "state": "running" if sessions else ("done" if b and hm >= b else "next")})
    pub = cfg.daemon_publish
    sched.append({"at": pub, "what": "The daily release: news, site, explanations",
                  "state": "running" if releasing else "next"})
    sched.sort(key=lambda x: (x["at"][:1].isdigit(), x["at"]))
    a_, _, b_ = a, "", b
    hours = [round((time.mktime(time.strptime(f"{day} {x}", "%Y-%m-%d %H:%M")) - start) / 60)
             for x in (a_, b_)] if a_ and b_ else []
    return {"generated": round(now), "timezone": "Asia/Shanghai (UTC+8)", "day": day,
            "start": round(start), "now_min": round((now - start) / 60, 1),
            "release_at": cfg.daemon_publish, "cc_hours": hours,
            "lanes": lanes, "today": today, "schedule": sched,
            "events": events}


def _research_tiers(conn, t0: float) -> dict[str, int]:
    """The research-level results approved since `t0`, counted as `research`
    counts them (one per blog post) and split by the post's tier (kb/research.py
    TIERS); a post whose theorems carry different tiers counts at its highest."""
    from .kb.research import TIER_RANK, TIERS

    best: dict[str, str] = {}
    try:
        rows = conn.execute(
            "SELECT COALESCE(json_extract(meta, '$.blog'), name), "
            "LOWER(COALESCE(json_extract(meta, '$.tier'), '')) FROM nodes WHERE "
            "CAST(json_extract(meta, '$.blog_approved') AS REAL) >= ?", (t0,)).fetchall()
    except Exception:  # noqa: BLE001 -- as `q`: a database without the table yet
        rows = []
    for post, tier in rows:
        t = tier if tier in TIER_RANK else ""
        if post not in best or (t and (not best[post] or TIER_RANK[t] > TIER_RANK[best[post]])):
            best[post] = t
    out = {t: 0 for t in reversed(TIERS)}
    for t in best.values():
        if t:
            out[t] += 1
    return out
