"""The daily's queues: the health section, Claude Code's keep quota, and the
hand-back of what it kept too long.

Run with `python3 tests/test_queues.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import time
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.cli import _assign_prover  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.kb import OpenProblems, Store, queues  # noqa: E402
from aftd.kb.threads import Threads  # noqa: E402

FAILS = 0
DAY = time.strftime("%Y-%m-%d")  # "yesterday" below is relative to now too


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def theorem(store, name, status="stated", age_days=0.0, **meta):
    n = store.add_node(name=name, kind="theorem", topic="graph_theory",
                       statement=f"theorem {name} : True", informal=f"{name} holds.",
                       status=status, meta=meta)
    if age_days:
        t = time.time() - age_days * 86400
        store.conn.execute("UPDATE nodes SET created_at=?, updated_at=? WHERE id=?", (t, t, n.id))
        store.conn.commit()
    return store.get(n.id)


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-queues-"))
    store = Store(tmp / "kb.sqlite3")
    ops = OpenProblems(store)
    cfg = Config()

    # ------------------------------------------------------------ hand-back
    old = theorem(store, "old_kept", age_days=9, assigned_prover="claude")
    fresh = theorem(store, "fresh_kept", age_days=2, assigned_prover="claude")
    held = theorem(store, "thread_goal", age_days=9, assigned_prover="claude")
    recent_day = theorem(store, "kept_on_recently", age_days=9, assigned_prover="claude",
                         kept_on=time.strftime("%Y-%m-%d", time.localtime(time.time() - 86400)))
    Threads(store).open("thread_goal", why="a researcher wants it", day=DAY)
    moved = queues.rebalance(store, cfg, DAY)
    check("what Claude Code kept 7+ days ago goes to the agents", moved == ["old_kept"], str(moved))
    m = store.get(old.id).meta
    check("and says so", m.get("assigned_prover") == "agents" and m.get("handed_back") == DAY, str(m))
    check("a fresh one stays", store.get(fresh.id).meta.get("assigned_prover") == "claude")
    check("an active thread's goal stays", store.get(held.id).meta.get("assigned_prover") == "claude")
    check("kept_on counts, not creation", store.get(recent_day.id).meta.get("assigned_prover") == "claude")
    check("the hand-back is an event",
          store.conn.execute("SELECT count(*) FROM events WHERE kind='handback'").fetchone()[0] == 1)
    check("and twice is a no-op", queues.rebalance(store, cfg, DAY) == [])

    # ---------------------------------------------------------- keep quota
    quota, kept, proved = queues.keep_quota(store, cfg, DAY)
    check("the quota is never below claude_keep_min", quota == cfg.claude_keep_min, str((quota, kept, proved)))
    for i in range(10):
        theorem(store, f"proved_from_queue_{i}", status="proved", age_days=3, assigned_prover="claude")
        n = store.by_name(f"proved_from_queue_{i}")
        store.conn.execute("UPDATE nodes SET updated_at=? WHERE id=?", (time.time() - 86400, n.id))
    store.conn.commit()
    quota, _, proved = queues.keep_quota(store, cfg, DAY)
    check("it follows what Claude Code proved from its queue (10 in 7 days -> 3)",
          proved == 10 and quota == max(cfg.claude_keep_min, 2), str((quota, proved)))

    out = io.StringIO()
    assigned = []
    with redirect_stdout(out):
        for i in range(quota + 2):
            meta: dict = {}
            _assign_prover(meta, {"prover": "claude"}, f"q{i}", store, cfg, DAY)
            assigned.append(meta["assigned_prover"])
            theorem(store, f"q{i}", **meta)
        meta = {}
        _assign_prover(meta, {"prover": "claude", "thread": "RT-1"}, "for_thread", store, cfg, DAY)
        meta2: dict = {}
        _assign_prover(meta2, {"prover": "claude", "proof": ":= trivial"}, "proved_now", store, cfg, DAY)
    check("beyond the quota a statement goes to the agents",
          assigned == ["claude"] * quota + ["agents"] * 2, str(assigned))
    check("and the operator is told", "keep quota" in out.getvalue())
    check("a thread's statement is not counted", meta.get("assigned_prover") == "claude")
    check("nor a proved one", meta2.get("assigned_prover") == "claude" and "kept_on" not in meta2)

    # --------------------------------------------------------- the section
    ops.add(title="Old entry", statement="s " * 20, origin="stated", topic="graph_theory")
    name = "kept by Claude Code, unproved"
    grows = "agents' prove queue"
    for d, size in (("2026-10-13", 1), ("2026-10-14", 2), ("2026-10-15", 3), ("2026-10-16", 4)):
        store.log("daily", "queues", None, day=d, queues={name: {"size": size, "oldest": 1},
                                                          grows: {"size": -10 + size, "oldest": 1}})
    lines, alerts = queues.section(store, ops, cfg, DAY)
    text = "\n".join(lines)
    check("the section lists each queue", "list entries without a Lean statement: 1" in text, text)
    size_now = queues.snapshot(store, ops)[name]["size"]
    check("a queue grown three days running is an alert",
          (size_now > 4) == any("grew 3 days running" in a for a in alerts), str(alerts))
    check("the agents' prove queue may grow: no alert", not any(grows in a for a in alerts), str(alerts))
    check("a phase that never ran is an alert", any("agents prove" in a and "ever" in a for a in alerts))
    check("the hand-back phase ran today", not any("hand-backs" in a for a in alerts), str(alerts))
    check("the quota is in the section", "keep quota today" in text)
    last = store.conn.execute("SELECT payload FROM events WHERE kind='queues' ORDER BY ts DESC").fetchone()[0]
    check("today's sizes are recorded", json.loads(last)["day"] == DAY)
    check("history keeps one snapshot per earlier day",
          len(queues.history(store, DAY)) == 4 and queues.history(store, "2026-10-14")[-1][name]["size"] == 1)

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
