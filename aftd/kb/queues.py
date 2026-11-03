"""The daily's queues: what waits for whom, how long, and whether it moves.

Each queue has a way in (a paper read, a statement kept, a failed proof) and
must have a way out. A queue only ever filled, or a phase no step runs any
more, does not fail: the work just stops happening. So once a day the sizes
are recorded (`events` daily/queues), and the gaps file says which queue grew
three days running and which phase has not run for three days.

What Claude Code holds -- what it kept for itself and what the agents handed
up -- waits in its inbox (aftd/kb/inbox.py) until it is done or returned:
the inbox may grow, but nothing in it is lost or handed back by the clock.
"""

from __future__ import annotations

import json
import time
from typing import Any, Callable

DAY = 86400.0
GROWING_DAYS = 3
# Queues allowed to grow: unproved statements pile up by design -- not every
# one is expected to be proved, and the Prover picks the most worth proving.
# Their size is still in the gaps file; only the alert is not raised.
# Listed below the stating bar: kept for a human, never stated by the agents,
# so its growth is the scout's reading, not a backlog.
BELOW_BAR = "listed, below the stating bar"
MAY_GROW = {"agents' prove queue", BELOW_BAR}
STALE_DAYS = 3

# Phase -> SQL for the time it last did something.
PHASES = {
    "agents formalize old list entries": "SELECT max(ts) FROM events WHERE agent='proposer' AND kind='formalize'",
    "agents prove": "SELECT max(ts) FROM attempts WHERE agent='prover'",
    "the frontier agents prove": "SELECT max(ts) FROM attempts WHERE agent LIKE 'operator:%'",
    "memory recall before a retry": "SELECT max(ts) FROM events WHERE agent='recall' AND kind='prefetch'",
    "the proposing lane pitches questions": "SELECT max(ts) FROM events WHERE kind='pitch'",
    "research-thread sessions": "SELECT max(ts) FROM thread_log WHERE kind='session'",
    "verdicts in memory": "SELECT max(updated_at) FROM statement_memory WHERE verdict IS NOT NULL AND verdict != ''",
    "Claude Code closes inbox items": "SELECT max(ts) FROM events WHERE agent='inbox' AND kind IN ('done','returned','threaded')",
}


def _kept_since(n: Any) -> float:
    """When Claude Code kept the node: when the agents handed it up (inbox.py),
    else the day `aftd add` recorded, else its creation."""
    if n.meta.get("handed_up"):
        return float(n.meta["handed_up"])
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


def snapshot(store, problems, now: float | None = None, cfg=None) -> dict[str, dict[str, float]]:
    """Each queue's size and its oldest item's age in days.

    With `cfg`, the two stating queues hold what the formalize lane takes
    (daily.formalize: tractability at the floor, results still fresh); the
    rest is one queue that may grow. On 2026-11-03, 454 of the 538 entries
    "waiting" were below the floor and raised the alert every day."""
    now = now or time.time()

    def q(items: list[float]) -> dict[str, float]:
        return {"size": len(items), "oldest": round(max((now - t) / DAY for t in items), 1) if items else 0}

    ops = [p for p in problems.all(status=["open", "formalized"])
           if not problems.has_statement(p) and not p.meta.get("unformalizable")]
    from .paper_results import PaperResults
    try:
        results = PaperResults(store).targets(max_tries=2)
    except Exception:  # an old store without the table
        results = []
    below = []
    if cfg is not None:
        floor = cfg.daily_formalize_min_tractability
        fresh = now - cfg.formalize_result_days * DAY
        takes = lambda x: x.tractability >= floor and int(x.meta.get("formalize_tries", 0)) < 2  # noqa: E731
        below = ([p.found_at for p in ops if not p.meta.get("candidate") and not takes(p)]
                 + [r.found_at for r in results if not (takes(r) and r.found_at >= fresh)])
        ops = [p for p in ops if p.meta.get("candidate") or takes(p)]
        results = [r for r in results if takes(r) and r.found_at >= fresh]
    kept = claude_kept(store)
    agents = [n for n in store.ready_to_prove() if n.meta.get("assigned_prover") != "claude"]
    parked = [n for n in store.nodes(status=["stated", "stuck"]) if n.meta.get("parked")]
    return {
        # The three ways into the knowledge base (the user, 2026-10-26): the
        # papers' proved results, the papers' open problems, new questions.
        "paper results without a Lean statement": q([r.found_at for r in results]),
        "list entries without a Lean statement": q([p.found_at for p in ops
                                                     if not p.meta.get("candidate")]),
        "adopted new questions without a Lean statement": q([p.found_at for p in ops
                                                              if p.meta.get("candidate")]),
        "kept by Claude Code, unproved": q([_kept_since(n) for n in kept]),
        "agents' prove queue": q([n.created_at for n in agents]),
        "parked open problems": q([n.updated_at for n in parked]),
        **({BELOW_BAR: q(below)} if cfg is not None else {}),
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


def rebalance(store, cfg, day: str, now: float | None = None,
              log: Callable[[str], None] = lambda m: None) -> list[str]:
    """Every statement Claude Code holds is an item of its inbox, so none is
    lost however long the inbox grows: one kept before the inbox existed gets
    its item here. Without Claude Code in the loop (`claude_code: false`),
    all it held goes back to the agents."""
    from .inbox import Inbox

    inbox = Inbox(store)
    out = []
    for n in claude_kept(store):
        if cfg.claude_code:
            if inbox.pending("prove", n.name) is None:
                inbox.add("prove", n.name, title=n.informal[:200], from_agent="claude",
                          why="kept by Claude Code to prove itself")
                out.append(n.name)
            continue
        store.update(n.id, meta=dict(n.meta, assigned_prover="agents", handed_back=day))
        if (it := inbox.pending("prove", n.name)) is not None:
            inbox.close(it, "returned", "Claude Code is out of the loop; back to the agents")
        store.log("daily", "handback", n.id, name=n.name, day=day)
        out.append(n.name)
    if out:
        log(f"daily: {len(out)} statement(s) Claude Code holds "
            + ("now in its inbox" if cfg.claude_code else "go to the agents")
            + f": {', '.join(out[:8])}{' ...' if len(out) > 8 else ''}")
    return out


def pitch_line(store, now: float) -> str:
    """The new questions of the last day: pitched, passed by the Referee,
    and Claude Code's decisions on the candidates."""
    pitched = passed = listed = 0
    for (p,) in store.conn.execute(
            "SELECT payload FROM events WHERE kind='pitch' AND ts>=?", (now - DAY,)):
        pitched += 1
        passed += bool(json.loads(p).get("candidate"))
        listed += bool(json.loads(p).get("listed"))
    try:
        decided = dict(store.conn.execute(
            "SELECT status, count(*) FROM question_candidates WHERE decided_at>=? GROUP BY status",
            (now - DAY,)).fetchall())
    except Exception:  # an old store without the table
        decided = {}
    return (f"New questions, last 24 h: {pitched} pitched, {passed} passed by the Referee, "
            f"{listed} more put on the list as plain entries; "
            f"{decided.get('adopted', 0)} adopted, {decided.get('dropped', 0)} dropped.")


def section(store, problems, cfg, day: str, now: float | None = None,
            record: bool = True) -> tuple[list[str], list[str]]:
    """The gaps file's queue section, and its alerts (also for the log)."""
    now = now or time.time()
    snap = snapshot(store, problems, now, cfg)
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
    lines += ["", pitch_line(store, now)]
    from .inbox import Inbox
    waiting = Inbox(store).items()
    kinds = {}
    for it in waiting:
        kinds[it.kind] = kinds.get(it.kind, 0) + 1
    lines += ["", f"Claude Code's inbox: {len(waiting)} item(s) waiting"
              + (" (" + ", ".join(f"{k} {v}" for k, v in kinds.items()) + ")" if kinds else "")
              + "; `aftd inbox` lists them.", ""]
    lines += ["Phases, last run:", ""]
    for name, ts in phases(store).items():
        ago = None if ts is None else (now - ts) / DAY
        lines.append(f"- {name}: " + ("never" if ago is None else f"{ago:.1f} days ago"))
        if ago is None or ago > STALE_DAYS:
            alerts.append(f"phase '{name}' has not run " + ("ever" if ago is None else f"for {ago:.0f} days"))
    if alerts:
        lines += ["", "Alerts:", ""] + [f"- {a}" for a in alerts]
    return lines + [""], alerts
