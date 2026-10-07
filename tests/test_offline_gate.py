"""A proof the REPL accepts but `lake build` rejects is not proved.

Run with `python3 tests/test_offline_gate.py` (no Lean: the environment is a
stub whose offline build fails or succeeds on demand).
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.lean import CheckResult
from aftd.kb import Store

FAILS = 0


def check(label: str, cond: bool) -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label)
    if not cond:
        FAILS += 1


class StubEnv:
    def __init__(self):
        self.build_ok = True
        self.files: set[str] = set()

    def node_module(self, name):
        return f"AFTD.Kb.{name}"

    def write_node_file(self, node, deps):
        self.files.add(node.name)

    def remove_node_file(self, name):
        self.files.discard(name)

    def regenerate_root(self, names):
        pass

    def lake_build(self, targets, timeout=None):
        if self.build_ok:
            return True, "Build completed successfully."
        return False, "error: x.lean:3:6: Tactic `rewrite` failed\nerror: build failed"


def main() -> int:
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    env = StubEnv()
    kb = KnowledgeBase(Config(), store, env)
    verified = CheckResult(ok=True, verified=True, axioms={"t": ["propext"]})

    def add(name):
        return store.add_node(
            name=name, kind="theorem", topic="t",
            statement=f"theorem {name} : True", status="proving",
        )

    env.build_ok = False
    a = add("repl_only")
    check("accept_proof refuses what lake build rejects",
          kb.accept_proof(a, ":= trivial", check=verified) is False)
    fresh = store.get(a.id)
    check("the node is not proved", fresh.status == "proving")
    check("its proof is not kept", fresh.proof == "")
    check("the build error is the node's last error", "rewrite" in fresh.last_error)
    check("the reason is handed to the prover", "OFFLINE BUILD REJECTED" in kb.last_rejection)
    check("its module is removed", "repl_only" not in env.files)

    env.build_ok = True
    b = add("builds_offline")
    check("accept_proof takes what lake build accepts",
          kb.accept_proof(b, ":= trivial", check=verified) is True)
    check("that node is proved", store.get(b.id).status == "proved")
    check("its module stays", "builds_offline" in env.files)

    # While `lake build` runs, the store must not call the node proved: anyone
    # reading it then (a publish, another session) would take an unchecked proof.
    seen: list[str] = []
    env.build_ok = True
    d = add("mid_build")
    real_build = env.lake_build

    def watching_build(targets, timeout=None):
        seen.append(store.get(d.id).status)
        return real_build(targets, timeout)

    env.lake_build = watching_build
    kb.accept_proof(d, ":= trivial", check=verified)
    env.lake_build = real_build
    check("the node is not proved while its build runs", seen == ["proving"])

    # A build that raises is a failed build, not a pass.
    def raising_build(targets, timeout=None):
        raise OSError("lake: not found")

    env.lake_build = raising_build
    e = add("build_raises")
    check("accept_proof refuses when the build raises",
          kb.accept_proof(e, ":= trivial", check=verified) is False)
    check("that node is not proved", store.get(e.id).status != "proved")
    check("its proof is not kept", store.get(e.id).proof == "")
    check("its module is removed", "build_raises" not in env.files)
    env.lake_build = real_build

    # Cleanup that raises after a rejection (2026-10-06: `.DS_Store` in the Kb
    # directory) must not leave the node proved.
    env.build_ok = False
    real_remove = env.remove_node_file

    def raising_remove(name):
        raise NotADirectoryError(f"Kb/.DS_Store/{name}.lean")

    env.remove_node_file = raising_remove
    f = add("cleanup_raises")
    check("accept_proof refuses when cleanup raises",
          kb.accept_proof(f, ":= trivial", check=verified) is False)
    check("that node is not proved", store.get(f.id).status != "proved")
    env.remove_node_file = real_remove

    # A definition added with `add` is proved only after its module builds.
    seen.clear()

    def watching_def_build(targets, timeout=None):
        seen.append(store.by_name("def_mid_build").status)
        return real_build(targets, timeout)

    env.lake_build = watching_def_build
    env.build_ok = True
    kb.env.elaborate = lambda *a, **k: CheckResult(ok=True, verified=True, axioms={})
    kb.env.name_is_free = lambda name: True
    r = kb.add_declaration(name="def_mid_build", kind="def", topic="t",
               statement="def def_mid_build : Nat", body=":= 1")
    check("a definition is not proved while its build runs",
          bool(seen) and seen[0] != "proved")
    check("and is proved once it builds",
          r.ok and store.by_name("def_mid_build").status == "proved")
    env.build_ok = False
    seen.clear()
    r = kb.add_declaration(name="def_bad_build", kind="def", topic="t",
               statement="def def_bad_build : Nat", body=":= 2")
    check("a definition whose build fails is rejected",
          not r.ok and store.by_name("def_bad_build").status == "rejected")
    env.lake_build = real_build

    cfg = Config()
    cfg.offline_gate = False
    env.build_ok = False
    kb2 = KnowledgeBase(cfg, store, env)
    c = add("gate_off")
    check("with the gate off the REPL verdict stands",
          kb2.accept_proof(c, ":= trivial", check=verified) is True)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
