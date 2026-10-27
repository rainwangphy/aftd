"""What a fresh REPL session may import compiled instead of replaying.

`KnowledgeBase.compiled_log` is the longest prefix of the replay log whose
modules on disk match the recorded proofs and use only declared imports.
Unused requested helpers that became proved later do not invalidate them;
the required offline build still checks every module. Changed code, unexpected
imports and missing modules end the prefix. Run with
`$AFTD_PYTHON tests/test_compiled_log.py`; needs no Lean and no API key.
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path
from unittest.mock import patch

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
            p.write_text(kb.env.node_text(n, kb._module_deps(n)))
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

        write(nodes[3])
        helper = store.add_node(name="late_helper", kind="theorem", topic="algorithms",
                                statement="theorem late_helper : True", proof=":= trivial",
                                status="stated")
        store.add_edge(helper.id, b.id)
        # A requested but unproved helper is not imported into b's valid proof.
        write(b)
        old = paths[1].read_text()
        store.update(helper.id, status="proved")
        write(helper)
        got = kb.compiled_log()
        order = store.proved_in_order()
        all_modules = [kb.env.node_module(n.name) for n in order]
        check("a newly proved dependency does not force replay of the suffix",
              [m for _, _, m in got] == all_modules)
        check("a cache lookup does not rewrite the existing module", paths[1].read_text() == old)
        check("a cache lookup leaves the recorded proof unchanged", store.get(b.id).proof == b.proof)

        builds = []

        def build(targets, timeout=None):
            builds.append(list(targets))
            return True, ""

        with patch.object(kb.env, "_lake_build_locked", side_effect=build):
            loaded, modules = kb.env.compiled_kb()
        check("existing sources must be built before the compiled prefix is loaded",
              builds == [all_modules] and modules == all_modules and len(loaded) == len(order))
        with patch.object(kb.env, "_lake_build_locked", return_value=(False, "rejected proof")):
            check("a failed offline build still prevents every compiled import",
                  kb.env.compiled_kb() == ([], []))

        unexpected = paths[1].read_text().replace("import AFTD.Prelude\n",
                                                "import AFTD.Prelude\nimport Unverified.Extra\n")
        paths[1].write_text(unexpected)
        before_b = all_modules[:next(i for i, n in enumerate(order) if n.id == b.id)]
        check("unexpected imports still end the prefix",
              [m for _, _, m in kb.compiled_log()] == before_b)
        check("unexpected module changes are not silently rewritten", paths[1].read_text() == unexpected)

        changed_proof = old.replace(":= trivial", ":= by trivial")
        paths[1].write_text(changed_proof)
        check("unused helper imports do not authorize a changed proof",
              [m for _, _, m in kb.compiled_log()] == before_b
              and paths[1].read_text() == changed_proof)
    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
