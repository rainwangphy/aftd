"""The daily's queues: the health section, and the inbox items for what
Claude Code holds.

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

    # ------------------------------------- what Claude Code holds is kept
    from aftd.kb.inbox import Inbox
    old = theorem(store, "old_kept", age_days=30, assigned_prover="claude")
    fresh = theorem(store, "fresh_kept", age_days=2, assigned_prover="claude")
    moved = queues.rebalance(store, cfg, DAY)
    check("what Claude Code holds, however old, is an item of its inbox",
          sorted(moved) == ["fresh_kept", "old_kept"]
          and Inbox(store).pending("prove", "old_kept") is not None, str(moved))
    check("and stays Claude Code's", store.get(old.id).meta.get("assigned_prover") == "claude")
    check("and twice is a no-op", queues.rebalance(store, cfg, DAY) == [])
    cfg.claude_code = False
    check("without Claude Code it all goes to the agents",
          sorted(queues.rebalance(store, cfg, DAY)) == ["fresh_kept", "old_kept"]
          and store.get(fresh.id).meta.get("assigned_prover") == "agents"
          and Inbox(store).pending("prove", "old_kept") is None)
    cfg.claude_code = True

    # ------------------------------------------- kept: an item of the inbox
    from aftd.kb.inbox import Inbox
    meta: dict = {}
    _assign_prover(meta, {"prover": "claude", "informal": "Kept."}, "kept_now", store, cfg, DAY)
    meta2: dict = {}
    _assign_prover(meta2, {"prover": "claude", "proof": ":= trivial"}, "proved_now", store, cfg, DAY)
    inbox = Inbox(store)
    check("a statement Claude Code keeps is an item of its inbox",
          meta["assigned_prover"] == "claude" and inbox.pending("prove", "kept_now") is not None
          and inbox.pending("prove", "proved_now") is None)
    meta3: dict = {}
    kept = _assign_prover(meta3, {"prover": "claude", "informal": "New."}, "not_added_yet",
                          store, cfg, DAY, file_item=False)
    check("a new statement is filed only once it is in the knowledge base",
          kept and meta3["assigned_prover"] == "claude"
          and inbox.pending("prove", "not_added_yet") is None)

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
    ops.add(title="Hard entry", statement="h " * 20, origin="stated", topic="graph_theory",
            tractability=1)
    full, lane = queues.snapshot(store, ops), queues.snapshot(store, ops, cfg=cfg)
    check("with cfg, an entry below the floor is not waiting to be stated",
          lane["list entries without a Lean statement"]["size"]
          == full["list entries without a Lean statement"]["size"] - 1
          and lane[queues.BELOW_BAR]["size"] >= 1, str(lane))
    check("the queue below the bar may grow", queues.BELOW_BAR in queues.MAY_GROW)
    check("the agents' prove queue may grow: no alert", not any(grows in a for a in alerts), str(alerts))
    check("a phase that never ran is an alert", any("agents prove" in a and "ever" in a for a in alerts))
    check("Claude Code's inbox work is a phase", "Claude Code closes inbox items" in text, text)
    check("the inbox is in the section", "Claude Code's inbox: 1 item(s)" in text, text)
    last = store.conn.execute("SELECT payload FROM events WHERE kind='queues' ORDER BY ts DESC").fetchone()[0]
    check("today's sizes are recorded", json.loads(last)["day"] == DAY)
    check("history keeps one snapshot per earlier day",
          len(queues.history(store, DAY)) == 4 and queues.history(store, "2026-10-14")[-1][name]["size"] == 1)

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
