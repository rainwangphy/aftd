"""Consistency checks: where a step ran and should have left something, and did not.

The bugs that slip through here do not fail: a step exits 0 having done
nothing ("0 draft(s)"), a count reads 0, a page says "Working" all day. Each
check below compares what went in with what came out, from the database, the
logs and the files only -- no model, no Lean, no network -- and says in one
line what looks wrong. `aftd check` prints them; the daily publish writes them
to logs/checks-<day>.md and into the day's state file.

A check that fails itself is reported as a finding, never raised: the checks
must not cost the publish anything.
"""

from __future__ import annotations

import datetime as dt
import json
import time
from dataclasses import dataclass
from pathlib import Path

from .config import Config

# `aftd add` round-trips new claims by default since this time (0c0c499,
# synced to the daily checkout at 2026-10-27 10:00 +08); earlier ones never were.
ROUNDTRIP_DEFAULT_SINCE = 1793066400.0
# How long each output may lag its input before it counts as missing.
DRAFT_LAG_HOURS = 2.0  # a research-level result -> its draft (drafting runs hourly)
REVIEW_LAG_HOURS = 24.0  # a draft -> its review
SILENT_HOURS = 3.0  # a working lane's log -> its next line
NO_PROOF_HOURS = 6.0  # the proving lane at work -> a proof
BACKUP_HOURS = 7.0  # backups run every 6 hours


@dataclass
class Finding:
    check: str
    text: str

    def line(self) -> str:
        return f"- **{self.check}**: {self.text}"


def _ago(t: float, now: float) -> str:
    h = (now - t) / 3600
    return f"{h:.1f} h" if h < 48 else f"{h / 24:.1f} days"


# ------------------------------------------------------------------ checks
def check_lanes(cfg: Config, store, now: float) -> list[str]:
    """Every lane runs, and one at work writes to its log."""
    from .daemon import Daemon, window_day
    from .status import _last_line, describe

    day = window_day(now, cfg.daemon_publish)
    before = window_day(now - 86400, cfg.daemon_publish)
    out = []
    for d in Daemon(cfg, log=lambda m: None).lanes():
        when, text = _last_line(cfg.log_dir / f"daemon{d.sfx}-{day}.log")
        if not text:
            when, text = _last_line(cfg.log_dir / f"daemon{d.sfx}-{before}.log")
        if not d.running():
            # cron restarts a lane within 5 minutes; a release restarts them all.
            if not when or now - when > 15 * 60:
                out.append(f"lane {d.lane} is not running"
                           + (f" (last log line {_ago(when, now)} ago)" if when else ""))
            continue
        state = "working" if d.lane == "scheduler" else describe(text)[0]
        if state == "working" and when and now - when > SILENT_HOURS * 3600:
            out.append(f"lane {d.lane} is at work but has written nothing for "
                       f"{_ago(when, now)}: {text[:120]!r}")
    return out


def check_proving(cfg: Config, store, now: float) -> list[str]:
    """The proving lane at work proves something now and then."""
    from .daemon import Daemon

    lane = Daemon(cfg, log=lambda m: None, lane="gemini")
    if not lane.running():
        return []  # check_lanes says so
    try:
        started = json.loads(lane.info_path.read_text()).get("started", 0)
    except (OSError, ValueError):
        started = 0
    since = max(now - NO_PROOF_HOURS * 3600, 0)
    if started > since:
        return []  # not up long enough to tell
    (last,) = store.conn.execute("SELECT MAX(ts) FROM events WHERE kind='node_proved'").fetchone()
    if last is None or last < since:
        return [f"nothing proved for {_ago(last, now) if last else 'ever'} "
                f"while the proving lane runs"]
    return []


def check_research_posts(cfg: Config, store, now: float) -> list[str]:
    """A research-level result gets a blog draft within the hour."""
    from .agents.blog import gather

    first = dict(store.conn.execute(
        "SELECT node_id, MIN(ts) FROM events WHERE kind='node_proved' "
        "AND node_id IS NOT NULL GROUP BY node_id"))
    out = []
    for st in gather(store, days=cfg.blog_days, now=now, publish_at=cfg.daemon_publish):
        waiting = [n for n in st.theorems if not n.meta.get("blog")]
        if not waiting:
            continue
        t = min(first.get(n.id, n.created_at) for n in waiting)
        if now - t > DRAFT_LAG_HOURS * 3600:
            out.append(f"{', '.join(n.name for n in waiting)} ({st.key}): research-level, "
                       f"proved {_ago(t, now)} ago, no blog draft")
    return out


def check_drafts(cfg: Config, store, now: float) -> list[str]:
    """A draft is reviewed, and an approved post is on the site."""
    from .agents.blog import BLOG_DIR, all_posts, drafts_dir
    from .kb.inbox import Inbox

    inbox = Inbox(store)
    out = []
    for p in all_posts(cfg):
        if p.status == "approved":
            if not (cfg.root / BLOG_DIR / f"{p.slug}.json").is_file():
                out.append(f"post {p.slug} is approved but not in {BLOG_DIR}")
        elif p.status == "draft":
            try:
                t = (drafts_dir(cfg) / f"{p.slug}.json").stat().st_mtime
            except OSError:
                continue
            if now - t > REVIEW_LAG_HOURS * 3600 and inbox.pending("review_post", p.slug) is None:
                out.append(f"draft {p.slug} has waited {_ago(t, now)} with no review "
                           f"in the inbox")
    return out


def check_roundtrip(cfg: Config, store, now: float) -> list[str]:
    """`aftd add` round-trips every new claim unless told not to."""
    from .cli import ROUNDTRIP_PROVENANCES

    since = max(now - 86400, ROUNDTRIP_DEFAULT_SINCE)
    marks = ",".join("?" * len(ROUNDTRIP_PROVENANCES))
    rows = store.conn.execute(
        "SELECT name FROM nodes WHERE created_at >= ? AND origin LIKE 'operator:%' "
        "AND origin != 'operator:import' AND json_extract(meta, '$.lean_from') IS NULL "
        "AND json_extract(meta, '$.roundtrip') IS NULL "
        f"AND json_extract(meta, '$.provenance') IN ({marks})",
        (since, *ROUNDTRIP_PROVENANCES)).fetchall()
    if not rows:
        return []
    names = [r[0] for r in rows]
    return [f"{len(names)} claim(s) added without the round trip in the last day: "
            + ", ".join(names[:8]) + (" ..." if len(names) > 8 else "")]


def check_proposing(cfg: Config, store, now: float) -> list[str]:
    """A proposing session that ran pitched something."""
    from .daemon import publish_time, window_day
    from .pitch import today_counts

    if not cfg.proposing_lane:
        return []
    day = window_day(now, cfg.daemon_publish)
    try:
        done = json.loads((cfg.db_path.parent / "proposing.json").read_text())
    except (OSError, ValueError):
        return []
    starts = done.get("starts", []) if done.get("day") == day else []
    # Only sessions long over: one at work may not have pitched yet.
    over = [t for t in starts if now - t > 2 * 3600]
    if not over:
        return []
    pitched, _ = today_counts(store, cfg.propose_agent, publish_time(day, cfg.daemon_publish) - 86400)
    if pitched == 0:
        return [f"{len(over)} proposing session(s) ran today and pitched nothing"]
    return []


def check_status_page(cfg: Config, store, now: float) -> list[str]:
    """The status page's file is fresh."""
    if cfg.status_minutes <= 0 or not cfg.scheduler_lane:
        return []
    path = cfg.root / "state" / "status-branch" / "status.json"
    try:
        gen = json.loads(path.read_text()).get("generated", 0)
    except (OSError, ValueError):
        return [f"no status page file at {path.relative_to(cfg.root)}"]
    if now - gen > (3 * cfg.status_minutes + 5) * 60:
        return [f"the status page was last written {_ago(gen, now)} ago "
                f"(every {cfg.status_minutes} min expected)"]
    return []


def check_news(cfg: Config, store, now: float) -> list[str]:
    """Yesterday's release made its News entry."""
    path = cfg.root / "platform" / "web" / "news.json"
    try:
        entries = json.loads(path.read_text()).get("entries") or []
    except (OSError, ValueError):
        return []  # no site here
    dates = [e.get("date", "") for e in entries if isinstance(e, dict)]
    latest = max(dates, default="")
    want = (dt.date.fromtimestamp(now) - dt.timedelta(days=1)).isoformat()
    if latest < want:
        return [f"the latest News entry is of {latest or 'no day'}; {want}'s release left none"]
    return []


def check_publish(cfg: Config, store, now: float) -> list[str]:
    """The last push to the public site went through. A failed one leaves the
    site a day behind, while everything here looks done."""
    try:
        text = (cfg.log_dir / "daily.log").read_text(errors="replace")
    except OSError:
        return []  # no publishing here
    outcomes = [x for x in text.splitlines() if x in ("daily: publish ok", "daily: publish failed")]
    if outcomes and outcomes[-1].endswith("failed"):
        return ["the last publish to the public site failed (see logs/daily.log); "
                "the site still shows the day before"]
    return []


def check_backups(cfg: Config, store, now: float) -> list[str]:
    """The six-hourly backup ran and passed."""
    path = cfg.log_dir / "backup.log"
    try:
        lines = [x for x in path.read_text(errors="replace").splitlines() if x.strip()]
    except OSError:
        return []  # no backups here
    if not lines:
        return []
    last = lines[-1]
    try:
        t = time.mktime(time.strptime(last[:19], "%Y-%m-%d %H:%M:%S"))
    except ValueError:
        return [f"backup.log's last line has no time: {last[:120]!r}"]
    out = []
    if "ERROR" in last:
        out.append(f"the last backup failed: {last[:160]}")
    if now - t > BACKUP_HOURS * 3600:
        out.append(f"the last backup was {_ago(t, now)} ago")
    return out


def check_campaigns(cfg: Config, store, now: float) -> list[str]:
    """Each campaign has a blueprint, and its last session left it current."""
    from .kb.campaign import BLUEPRINT_DIR, active, campaigns, given_up, harvest_due, stalled
    out = []
    if cfg.codex_campaign and not active(store, cfg):
        d = Path(cfg.root) / BLUEPRINT_DIR
        picks = sorted(d.glob("candidates-*.md")) if d.is_dir() else []
        out.append("no campaign is worked any more"
                   + (": the next pick session chooses and starts them"
                      if getattr(cfg, "campaign_autostart", False) else
                      f": the candidates in {BLUEPRINT_DIR}/{picks[-1].name} wait for the "
                      "operator's choice" if picks else ""))
    for c in campaigns(store, cfg):
        if not c.status:
            out.append(f"campaign {c.name} is not in the knowledge base")
        elif c.status in ("proved", "rejected"):
            out.append(f"campaign {c.name} is settled ({c.status}): choose the next one")
        elif given_up(c, cfg):
            out.append(f"campaign {c.name} given up after {c.sessions} session(s) "
                       f"({stalled(c, cfg)}): choose the next one or take it out")
        elif harvest_due(c, cfg):
            pass  # its last session, finishing the partial results, is queued
        elif c.blueprint is None:
            if c.last_closed:
                out.append(f"campaign {c.name} has no blueprint after {c.sessions} session(s)")
        elif c.last_closed > c.blueprint_mtime + 600:
            out.append(f"campaign {c.name}: its last session ended {_ago(c.last_closed, now)} ago "
                       f"without updating the blueprint")
    return out


DISK_MIN_FREE = 0.04  # of a disk's size; / was at 97% on 2 November
QUICK_FAIL_MINUTES = 2.0  # a frontier session ending this soon did nothing
RELEASE_LOOP = 3  # times an item went back to the queue unworked


def check_disks(cfg: Config, store, now: float) -> list[str]:
    """Room on the disks the knowledge base, Lean's build and the logs live on."""
    import shutil
    out, seen = [], set()
    for p in (Path("/"), Path(cfg.db_path).parent, Path(cfg.root) / "lean", cfg.log_dir):
        try:
            p = p.resolve()
            u = shutil.disk_usage(p)
        except OSError:
            continue
        if u.total in seen:
            continue
        seen.add(u.total)
        if u.free < DISK_MIN_FREE * u.total:
            out.append(f"{p}: {u.free / 2**30:.0f} GiB free "
                       f"({100 * u.used / (u.used + u.free):.0f}% used)")
    return out


def check_frontier_sessions(cfg: Config, store, now: float) -> list[str]:
    """Frontier sessions that ran: in the last 24 h, those that exited within
    minutes with an error (out of credits, a usage limit, at capacity) did no
    work, though the inbox counts them as sessions."""
    import re
    heads, out = {}, []
    quick: dict[str, list[str]] = {}
    for day in {time.strftime("%Y-%m-%d", time.localtime(t)) for t in (now - 86400, now)}:
        f = cfg.log_dir / f"inbox-cc-{day}.log"
        if not f.exists():
            continue
        for m in re.finditer(r"^=== (\S+ \S+) (Codex|Claude Code) session (\d+)(.*)$",
                             f.read_text(errors="replace"), re.M):
            t = time.mktime(time.strptime(m[1], "%Y-%m-%d %H:%M:%S"))
            key = (m[2], m[3])
            ex = re.match(r" exited (\d+)", m[4])
            if not ex:
                heads[key] = t
            elif key in heads and t > now - 86400:
                if ex[1] != "0" and t - heads[key] < QUICK_FAIL_MINUTES * 60:
                    quick.setdefault(m[2], []).append(m[1][11:16])
                heads.pop(key)
    for agent, times in quick.items():
        if len(times) >= 3:
            out.append(f"{len(times)} {agent} sessions in the last 24 h exited at once with an "
                       f"error (last {times[-1]}): out of credits or at a limit? "
                       f"logs/.inbox-cc.<slot>.out has the message")
    return out


def check_returns(cfg: Config, store, now: float) -> list[str]:
    """Statements go back to the agents only after a try (cli.py `inbox
    return`), and an item put back unworked again and again is noticed."""
    from .kb.inbox import stats
    out = []
    untried = sum(r["untried"] for r in stats(store, now - 86400, cfg.log_dir)
                  if r["kind"] in ("prove", "deep"))
    if untried:
        out.append(f"{untried} statement(s) returned in the last 24 h with nothing tried")
    rows = store.conn.execute(
        "SELECT json_extract(payload, '$.item') AS it, count(*) FROM events WHERE agent='inbox' "
        "AND kind='reopened' AND ts>=? GROUP BY it HAVING count(*) >= ?",
        (now - 3 * 86400, RELEASE_LOOP)).fetchall()
    for it, k in rows:
        out.append(f"IN-{it} went back to the queue unworked {k} times in 3 days: "
                   "no session will work it; retire it, return it after a try, or route it")
    return out


CHECKS = {
    "lanes": check_lanes,
    "proving": check_proving,
    "research posts": check_research_posts,
    "blog drafts": check_drafts,
    "round trip": check_roundtrip,
    "proposing": check_proposing,
    "status page": check_status_page,
    "news": check_news,
    "publish": check_publish,
    "backups": check_backups,
    "campaigns": check_campaigns,
    "disks": check_disks,
    "frontier sessions": check_frontier_sessions,
    "returns": check_returns,
}


def run(cfg: Config, store, now: float | None = None) -> list[Finding]:
    now = time.time() if now is None else now
    out = []
    for name, fn in CHECKS.items():
        try:
            out += [Finding(name, t) for t in fn(cfg, store, now)]
        except Exception as e:  # a check that breaks is itself a finding
            out.append(Finding(name, f"the check failed: {type(e).__name__}: {e}"))
    return out


def report(findings: list[Finding]) -> list[str]:
    """The findings as Markdown lines, under one heading."""
    head = [f"## Consistency checks: {len(findings)} problem(s)"
            if findings else "## Consistency checks: all pass", ""]
    if not findings:
        return head + [f"{len(CHECKS)} checks ({', '.join(CHECKS)}) found nothing missing.", ""]
    return head + [f.line() for f in findings] + [""]


def write(cfg: Config, store, day: str, now: float | None = None) -> tuple[Path, list[Finding]]:
    findings = run(cfg, store, now)
    out = cfg.log_dir / f"checks-{day}.md"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text("\n".join([f"# Checks, {day}", ""] + report(findings)) + "\n")
    return out, findings
