"""What a day counts as its own: one rule for the News entry (daily.py) and
the status page (status.py), so the page's numbers at the release are the
entry's. They were counted apart until 2026-10-27, when the page said 421
proved and the entry 296: the page counted every declaration Lean accepted,
definitions and other sessions' lemmas too.

    stated   the theorems a daily run stated for the day (`meta.daily`)
    proved   the theorems proved on the daily run's account (`made_today`),
             with trusted axioms only

The rest Lean accepted the same day is counted beside them, never in them.
"""

from __future__ import annotations

from typing import Collection

from ..config import TRUSTED_AXIOMS
from .store import Node, Store

# A node these made since the day began is the day's, tagged or not: the
# Proposer's statements, the Manager's lemmas, the Prover's disproofs.
DAILY_ORIGINS = ("proposer", "manager", "prover")


def clean(n: Node) -> bool:
    """Proved with the trusted axioms only."""
    axioms = [a.strip() for a in (n.axioms or "").split(",") if a.strip()]
    return all(a in TRUSTED_AXIOMS for a in axioms)


def todays(store: Store, day: str) -> list[Node]:
    """Every node a daily run made for `day` (`meta.daily`), any status."""
    rows = store.conn.execute("SELECT * FROM nodes WHERE json_extract(meta, '$.daily') = ? "
                              "ORDER BY created_at", (day,))
    return [Node.from_row(r) for r in rows]


def made_today(store: Store, t0: float, seq0: int, proven: Collection[int] = ()) -> list[Node]:
    """What Lean accepted since `seq0` on the daily run's account: what its
    Prover proved (`proven`, this process's), what a daily run posed, today
    or earlier (`meta.daily`), and what the agents made since `t0`.

    Keyed on the append-only `proved_seq`, not on timestamps alone: another
    session may be proving its own nodes in the same database meanwhile, and
    any metadata edit moves `updated_at`."""
    rows = store.conn.execute("SELECT * FROM nodes WHERE status = 'proved' AND proved_seq > ? "
                              "ORDER BY created_at", (seq0,))
    return [n for n in map(Node.from_row, rows)
            if n.id in proven or n.meta.get("daily")
            or (n.created_at >= t0 and n.origin in DAILY_ORIGINS)]


def proved(store: Store, t0: float, seq0: int, proven: Collection[int] = ()) -> list[Node]:
    """The day's proved theorems, as the News entry lists them."""
    return [n for n in made_today(store, t0, seq0, proven) if n.kind == "theorem" and clean(n)]


def counts(store: Store, day: str, t0: float, seq0: int) -> dict[str, int]:
    """The day so far: `stated` and `proved` as the News entry counts them,
    and `stated_other` / `proved_other`, the rest Lean accepted since the day
    began (definitions, other sessions' lemmas, statements of earlier days)."""
    q = lambda sql, *a: store.conn.execute(sql, a).fetchone()[0]  # noqa: E731
    stated = sum(1 for n in todays(store, day) if n.kind == "theorem")
    done = len(proved(store, t0, seq0))
    return {
        "stated": stated,
        "stated_other": max(0, q("SELECT COUNT(*) FROM nodes WHERE created_at >= ?", t0)
                            - q("SELECT COUNT(*) FROM nodes WHERE created_at >= ? AND kind = 'theorem' "
                                "AND json_extract(meta, '$.daily') = ?", t0, day)),
        "proved": done,
        "proved_other": max(0, q("SELECT COUNT(*) FROM nodes WHERE status = 'proved' "
                                 "AND proved_seq > ?", seq0) - done),
    }


# Who made a node, for the history's columns: the daemon's agents, Claude
# Code's and Codex's sessions, and the library imports (counted apart: one
# import lands thousands of declarations in a day).
ORIGIN_GROUPS = (("agents", ("proposer", "manager", "prover", "restored")),
                 ("claude", ("operator:claude",)),
                 ("codex", ("operator:codex", "codex")),
                 ("import", ("operator:import",)))


def origin_group(origin: str) -> str:
    for g, names in ORIGIN_GROUPS:
        if origin in names:
            return g
    return "agents" if not origin.startswith("operator:") else origin.split(":", 1)[1]


def history(store: Store) -> list[dict]:
    """Each reading day since the first one, from the database alone.

    A reading day runs from its `daily_start` (20:00 the evening before)
    to the next one, as the "Daily reading" commits count it; what Lean
    accepted is placed by its append-only `proved_seq` against each day's
    `seq0`, so every session's work lands in the day it was done. Theorems
    (and lemmas) with trusted axioms only, as `clean`; definitions are
    counted apart."""
    import bisect
    import json

    from ..llm import estimate_cost

    q = store.conn.execute
    starts: dict[str, tuple[float, int]] = {}
    for ts, payload in q("SELECT ts, payload FROM events WHERE kind = 'daily_start' ORDER BY ts"):
        try:
            p = json.loads(payload)
        except (TypeError, ValueError):
            continue
        if p.get("day") and p["day"] not in starts:
            starts[p["day"]] = (float(p.get("t0") or ts), int(p.get("seq0") or 0))
    days = sorted(starts, key=lambda d: starts[d])
    if not days:
        return []
    seqs = [starts[d][1] for d in days]
    t0s = [starts[d][0] for d in days]
    rows = {d: {"day": d, "proved": 0, "agents": 0, "claude": 0, "codex": 0,
                "defs": 0, "imported": 0, "stated": 0, "papers": 0,
                "problems": 0, "cost": 0.0} for d in days}

    def by_seq(seq: int) -> str | None:
        i = bisect.bisect_left(seqs, seq) - 1  # seq0 is the last seq before the day
        return days[i] if i >= 0 else None

    def by_ts(ts: float) -> str | None:
        i = bisect.bisect_right(t0s, ts) - 1
        return days[i] if i >= 0 else None

    for kind, origin, axioms, seq in q("SELECT kind, origin, axioms, proved_seq FROM nodes "
                                       "WHERE status = 'proved' AND proved_seq IS NOT NULL"):
        d = by_seq(int(seq))
        if d is None:
            continue
        r, g = rows[d], origin_group(origin or "")
        if g == "import":
            r["imported"] += 1
        elif kind in ("theorem", "lemma"):
            if all(a.strip() in TRUSTED_AXIOMS for a in (axioms or "").split(",") if a.strip()):
                r["proved"] += 1
                r[g if g in ("claude", "codex") else "agents"] += 1
        else:
            r["defs"] += 1
    for kind, origin, ts in q("SELECT kind, origin, created_at FROM nodes"):
        if kind in ("theorem", "lemma") and origin_group(origin or "") != "import":
            if (d := by_ts(ts)):
                rows[d]["stated"] += 1
    for verdict, ts in q("SELECT verdict, scanned_at FROM scouted_papers"):
        if (verdict or "").startswith("read") and ts and (d := by_ts(float(ts))):
            rows[d]["papers"] += 1
    for (ts,) in q("SELECT found_at FROM open_problems"):
        if ts and (d := by_ts(float(ts))):
            rows[d]["problems"] += 1
    for ts, m, i, o, cr, cw in q("SELECT ts, model, input_tokens, output_tokens, cache_read, "
                                 "cache_write FROM usage WHERE ts >= ?", (t0s[0],)):
        if (d := by_ts(ts)):
            rows[d]["cost"] += estimate_cost(m, i, o, cr, cw)
    return [rows[d] for d in days]
