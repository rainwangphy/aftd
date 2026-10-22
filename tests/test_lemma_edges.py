"""A theorem proved without a lemma it was split into drops that lemma's edge.

Run with `python3 tests/test_lemma_edges.py` (no Lean, no API key).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import Store  # noqa: E402
from aftd.kb.knowledge_base import KnowledgeBase  # noqa: E402

FAILS = 0


def check(label: str, cond: bool) -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label)
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp())
    store = Store(tmp / "kb.sqlite3")
    mk = lambda name, status: store.add_node(name=name, kind="theorem", topic="t",
                                             statement=f"theorem {name} : True", status=status)
    parent, used, unused, done = (mk("parent_thm", "proved"), mk("used_lemma", "stated"),
                                  mk("unused_lemma", "stated"), mk("proved_lemma", "proved"))
    for lemma in (used, unused, done):
        store.add_edge(lemma.id, parent.id, kind="lemma_of")
    module = lambda name: f"AFTD.Kb.{name}"
    (tmp / "parent_thm.lean").write_text("import AFTD.Prelude\nimport AFTD.Kb.used_lemma\n")
    logged: list[str] = []
    fake = types.SimpleNamespace(
        env=types.SimpleNamespace(node_path=lambda name: tmp / f"{name}.lean", node_module=module),
        store=store, log=logged.append)
    KnowledgeBase._drop_unused_lemmas(fake, parent)
    deps = {n.name for n in store.direct_deps(parent.id)}
    check("an unproved lemma the module does not import loses its edge", "unused_lemma" not in deps)
    check("one it imports, and a proved one, keep theirs",
          {"used_lemma", "proved_lemma"} <= deps)
    check("the drop is logged", any("unused_lemma" in m for m in logged))
    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
