"""What a fresh REPL session may import compiled instead of replaying.

`KnowledgeBase.compiled_log` is the longest prefix of the replay log whose
modules on disk are what the knowledge base would write now. The module
comment and the order of the imports do not matter; the code does, and the
first node whose module differs (or is missing) ends the prefix, since what
comes after it may build on it. Run with `python3 tests/test_compiled_log.py`;
needs no Lean and no API key.
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb.knowledge_base import KnowledgeBase  # noqa: E402

FAILS = 0


def check(what: str, ok: bool, detail: str = "") -> None:
    global FAILS
    print(f"  {'PASS' if ok else 'FAIL'}  {what}" + (f"   {detail}" if detail and not ok else ""))
    FAILS += not ok


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        cfg = Config()
        cfg.lean_dir = str(Path(d) / "lean")
        store = Store(Path(d) / "kb.sqlite3")
        kb = KnowledgeBase.open(cfg, store)
        nodes = []
        for name in ("a", "b", "c", "d"):
            n = store.add_node(name=name, kind="theorem", topic="algorithms",
                               statement=f"theorem {name} : True", proof=":= trivial",
                               status="stated")
            nodes.append(n)
            time.sleep(0.01)
        a, b, c, _ = nodes
        store.add_edge(a.id, b.id)
        store.add_edge(a.id, c.id)
        store.add_edge(b.id, c.id)
        for n in nodes:
            store.update(n.id, status="proved")

        def write(n):
            n = store.get(n.id)
            p = kb.env.node_path(n.name)
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(kb.env.node_text(n, [x.name for x in store.direct_deps(n.id)]))
            return p

        names = lambda: [kb.env.node_module(m) for m in ("a", "b", "c", "d")]  # noqa: E731
        check("nothing written, nothing compiled", kb.compiled_log() == [])
        paths = [write(n) for n in nodes]
        got = [m for _, _, m in kb.compiled_log()]
        check("every module as the knowledge base writes it", got == names(), str(got))

        text = paths[2].read_text()
        head, rest = text.split("\n\n", 1)
        imports = head.split("\n")
        paths[2].write_text("\n".join([imports[0], *reversed(imports[1:])]) + "\n\n"
                            + rest.replace("Topic:", "An older comment.\n\nTopic:"))
        got = [m for _, _, m in kb.compiled_log()]
        check("the module comment and the import order do not matter", got == names(), str(got))

        paths[1].write_text(paths[1].read_text().replace(":= trivial", ":= by trivial"))
        got = [m for _, _, m in kb.compiled_log()]
        check("a module whose code differs ends the prefix", got == names()[:1], str(got))

        write(nodes[1])
        paths[3].unlink()
        got = [m for _, _, m in kb.compiled_log()]
        check("a missing module ends it too", got == names()[:3], str(got))
        check("each entry carries the node's source, as the replay would",
              [s for _, s, _ in kb.compiled_log()] == [store.get(n.id).source() for n in nodes[:3]])
    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
