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
