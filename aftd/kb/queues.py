"""The daily's queues: what waits for whom, how long, and whether it moves.

Each queue has a way in (a paper read, a statement kept, a failed proof) and
must have a way out. A queue only ever filled, or a phase no step runs any
more, does not fail: the work just stops happening. So once a day the sizes
are recorded (`events` daily/queues), and the gaps file says which queue grew
three days running and which phase has not run for three days.

Two rules keep Claude Code's own queue moving:

- what it kept for itself and has not proved in `claude_keep_days` goes back
  to the agents (unless a research thread holds it): their Prover retries it
  with memory's record of the earlier attempts, and when its budget is spent
  the usual decomposition and retire/park path gives it a verdict;
- it keeps at most a quota a day, about what it has been proving from that
  queue; beyond the quota a statement goes to the agents (`aftd add`).
"""

from __future__ import annotations

import json
import math
import time
from typing import Any, Callable

DAY = 86400.0
GROWING_DAYS = 3
# Queues allowed to grow: unproved statements pile up by design -- not every
# one is expected to be proved, and the Prover picks the most worth proving.
# Their size is still in the gaps file; only the alert is not raised.
MAY_GROW = {"agents' prove queue"}
STALE_DAYS = 3

# Phase -> SQL for the time it last did something.
PHASES = {
    "agents formalize old list entries": "SELECT max(ts) FROM events WHERE agent='proposer' AND kind='formalize'",
    "agents prove": "SELECT max(ts) FROM attempts WHERE agent='prover'",
    "Claude Code prove": "SELECT max(ts) FROM attempts WHERE agent='operator:claude'",
    "memory recall before a retry": "SELECT max(ts) FROM events WHERE agent='recall' AND kind='prefetch'",
    "research-thread sessions": "SELECT max(ts) FROM thread_log WHERE kind='session'",
    "verdicts in memory": "SELECT max(updated_at) FROM statement_memory WHERE verdict IS NOT NULL AND verdict != ''",
    "hand-backs to the agents": "SELECT max(ts) FROM events WHERE agent='daily' AND kind='handback'",
}


def _kept_since(n: Any) -> float:
    """When Claude Code kept the node: the day `aftd add` recorded, else its creation."""
    day = n.meta.get("kept_on") or ""
    if day:
        try:
            return time.mktime(time.strptime(day, "%Y-%m-%d"))
        except ValueError:
            pass
    return n.created_at


def claude_kept(store) -> list:
    return [n for n in store.nodes(status=["stated", "stuck"])
            if n.kind == "theorem" and n.meta.get("assigned_prover") == "claude"
            and not n.meta.get("parked")]


def thread_held(store) -> set[str]:
    """Names an active research thread holds: its goal and its ladder."""
    from .threads import Threads

    th = Threads(store)
    out: set[str] = set()
    for t in th.all(status="active"):
        out.add(t.goal)
        for x in th.ladder(t):
            out.add(getattr(x, "name", x))
    return out


def snapshot(store, problems, now: float | None = None) -> dict[str, dict[str, float]]:
    """Each queue's size and its oldest item's age in days."""
    now = now or time.time()

    def q(items: list[float]) -> dict[str, float]:
        return {"size": len(items), "oldest": round(max((now - t) / DAY for t in items), 1) if items else 0}

    ops = [p for p in problems.all(status=["open", "formalized"])
           if not problems.has_statement(p) and not p.meta.get("unformalizable")]
    kept = claude_kept(store)
    agents = [n for n in store.ready_to_prove() if n.meta.get("assigned_prover") != "claude"]
    parked = [n for n in store.nodes(status=["stated", "stuck"]) if n.meta.get("parked")]
    return {
        "list entries without a Lean statement": q([p.found_at for p in ops]),
        "kept by Claude Code, unproved": q([_kept_since(n) for n in kept]),
        "agents' prove queue": q([n.created_at for n in agents]),
        "parked open problems": q([n.updated_at for n in parked]),
    }


def phases(store) -> dict[str, float | None]:
    out = {}
    for name, sql in PHASES.items():
        try:
            out[name] = store.conn.execute(sql).fetchone()[0]
        except Exception:  # a table an old store lacks
            out[name] = None
    return out


def history(store, day: str) -> list[dict]:
    """The last snapshot of each earlier day, oldest first."""
    by_day: dict[str, dict] = {}
    for (payload,) in store.conn.execute(
            "SELECT payload FROM events WHERE agent='daily' AND kind='queues' ORDER BY ts"):
        d = json.loads(payload)
        if d.get("day") and d["day"] < day:
            by_day[d["day"]] = d.get("queues", {})
    return [by_day[k] for k in sorted(by_day)]


def keep_quota(store, cfg, day: str, now: float | None = None) -> tuple[int, int, int]:
    """(quota, kept today, proved from the kept queue in the last 7 days).

    The quota is what Claude Code has been proving from its queue a day,
    rounded up, and never below `claude_keep_min`: keeping more than it
    proves only makes the queue longer.
    """
    now = now or time.time()
    proved = sum(1 for n in store.nodes(status="proved")
                 if n.meta.get("assigned_prover") == "claude" and n.updated_at >= now - 7 * DAY
                 and n.updated_at - n.created_at > 3600)
    kept_today = sum(1 for n in store.nodes(status=["stated", "stuck", "proved"])
                     if n.meta.get("kept_on") == day)
    return max(cfg.claude_keep_min, math.ceil(proved / 7)), kept_today, proved


def rebalance(store, cfg, day: str, now: float | None = None,
              log: Callable[[str], None] = lambda m: None) -> list[str]:
    """Hand back to the agents what Claude Code kept `claude_keep_days` ago
    and has not proved, unless an active research thread holds it. Without
    Claude Code in the loop (`claude_code: false`), all it kept."""
    now = now or time.time()
    held = thread_held(store)
    out = []
    for n in claude_kept(store):
        if cfg.claude_code and (n.name in held or now - _kept_since(n) < cfg.claude_keep_days * DAY):
            continue
        meta = dict(n.meta, assigned_prover="agents", handed_back=day)
        store.update(n.id, meta=meta)
        store.log("daily", "handback", n.id, name=n.name, day=day,
                  kept_days=round((now - _kept_since(n)) / DAY, 1))
        out.append(n.name)
    if out:
        log(f"daily: {len(out)} statement(s) Claude Code kept {cfg.claude_keep_days}+ days "
            f"go to the agents: {', '.join(out[:8])}{' ...' if len(out) > 8 else ''}")
    return out


def section(store, problems, cfg, day: str, now: float | None = None,
            record: bool = True) -> tuple[list[str], list[str]]:
    """The gaps file's queue section, and its alerts (also for the log)."""
    now = now or time.time()
    snap = snapshot(store, problems, now)
    past = history(store, day)
    if record:
        store.log("daily", "queues", None, day=day, queues=snap)
    alerts = []
    lines = ["## Queues (size, oldest in days, change since the last day)", ""]
    for name, q in snap.items():
        prev = past[-1].get(name, {}).get("size") if past else None
        delta = "" if prev is None else f", {q['size'] - prev:+d}"
        lines.append(f"- {name}: {q['size']}, oldest {q['oldest']}{delta}")
        sizes = [h.get(name, {}).get("size") for h in past[-GROWING_DAYS:]] + [q["size"]]
        if name not in MAY_GROW and len(sizes) == GROWING_DAYS + 1 and None not in sizes and all(
                a < b for a, b in zip(sizes, sizes[1:])):
            alerts.append(f"queue '{name}' grew {GROWING_DAYS} days running "
                          f"({' -> '.join(str(s) for s in sizes)}): nothing takes from it fast enough")
    quota, kept_today, proved = keep_quota(store, cfg, day, now)
    lines += ["", f"Claude Code's keep quota today: {quota} (kept so far: {kept_today}; "
              f"proved from its queue in the last 7 days: {proved}). Beyond it `aftd add` "
              f"gives a statement to the agents; a thread's statements do not count.", ""]
    lines += ["Phases, last run:", ""]
    for name, ts in phases(store).items():
        ago = None if ts is None else (now - ts) / DAY
        lines.append(f"- {name}: " + ("never" if ago is None else f"{ago:.1f} days ago"))
        if ago is None or ago > STALE_DAYS:
            alerts.append(f"phase '{name}' has not run " + ("ever" if ago is None else f"for {ago:.0f} days"))
    if alerts:
        lines += ["", "Alerts:", ""] + [f"- {a}" for a in alerts]
    return lines + [""], alerts
