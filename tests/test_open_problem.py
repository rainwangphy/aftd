"""An open problem is parked, never rejected, and leaves the prove queue.

Run with `python3 tests/test_open_problem.py` (no Lean, no API key).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.store import Store

FAILS = 0


def check(label: str, cond: bool) -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label)
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp())
    store = Store(tmp / "kb.sqlite3")
    removed: list[str] = []
    env = types.SimpleNamespace(
        remove_node_file=removed.append, regenerate_root=lambda names: None
    )
    kb = KnowledgeBase(Config(), store, env)

    def add(name: str, meta: dict):
        return store.add_node(
            name=name,
            kind="theorem",
            topic="t",
            statement=f"theorem {name} : True",
            status="stated",
            meta=meta,
        )

    open_node = add("open_target", {"open_problem": True})
    plain = add("plain_target", {})

    check("an open problem is queued before it is parked",
          open_node.id in {n.id for n in store.ready_to_prove()})

    check("reject reports an open problem as parked", kb.reject(open_node, "out of reach") is False)
    fresh = store.get(open_node.id)
    check("a parked open problem is stuck, not rejected", fresh.status == "stuck")
    check("it is marked parked", fresh.meta.get("parked") is True)
    check("its Lean module is left alone", "open_target" not in removed)
    check("a parked open problem leaves the prove queue",
          open_node.id not in {n.id for n in store.ready_to_prove()})

    check("reject reports an ordinary node as rejected", kb.reject(plain, "wrong") is True)
    check("an ordinary node is rejected", store.get(plain.id).status == "rejected")

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
