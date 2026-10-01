"""A proof the REPL accepts but `lake build` rejects is not proved.

Run with `python3 tests/test_offline_gate.py` (no Lean: the environment is a
stub whose offline build fails or succeeds on demand).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.lean import CheckResult
from aftd.store import Store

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
