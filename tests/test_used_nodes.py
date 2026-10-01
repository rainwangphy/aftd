"""Dependency edges are read off the proof text, dotted names included.

`o.neg` uses the node `CatchUpOutcome.neg` without spelling its name; a missed
edge means a missing import, and the module then fails `lake build` although
the REPL accepted it. Run with `python3 tests/test_used_nodes.py` (no Lean).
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
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    kb = KnowledgeBase(Config(), store, types.SimpleNamespace())

    def add(name: str, status: str = "proved"):
        return store.add_node(
            name=name, kind="def", topic="t", statement=f"def {name} : Nat", status=status
        )

    add("CatchUpOutcome")
    add("CatchUpOutcome.neg")
    add("CatchUpOutcome.best")
    add("plain_lemma")

    def deps_of(name: str, source: str) -> set[str]:
        node = add(name, status="stated")
        kb._record_used_nodes(node, source)
        return {d.name for d in store.direct_deps(node.id)}

    got = deps_of("t1", "theorem t1 (o : CatchUpOutcome) : o.neg = o.neg := rfl")
    check("dot notation `o.neg` records CatchUpOutcome.neg", "CatchUpOutcome.neg" in got)
    check("the type name is recorded too", "CatchUpOutcome" in got)
    check("an unused dotted node is not recorded", "CatchUpOutcome.best" not in got)

    got = deps_of("t2", "theorem t2 : True := by unfold CatchUpOutcome.best; exact plain_lemma")
    check("a fully spelled dotted name is recorded", "CatchUpOutcome.best" in got)
    check("an undotted name is still recorded", "plain_lemma" in got)

    got = deps_of("t3", "theorem t3 : x.negative = 1 := rfl")
    check("`.negative` does not match `.neg`", "CatchUpOutcome.neg" not in got)

    got = deps_of("t4", "theorem t4 (l : CnfLit) : l.neg.neg = l := rfl")
    check("`.neg` on another type does not record CatchUpOutcome.neg",
          "CatchUpOutcome.neg" not in got)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
