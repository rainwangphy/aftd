"""The `num_bounds` / `num_ineq` tactics are where the agents and Lean need them.

`lean/AFTD/Tactic/NumBounds.lean` is not part of `AFTD.Prelude` (changing the
prelude rebuilds every module), so three things must hold instead: the REPL
imports it at startup; a node whose proof uses one of its tactics imports it
in its module, so that `lake build` of the node works, while every other
module is written exactly as before (so the compiled knowledge base stays
valid); and the root `AFTD.lean` imports it, so `lake build` builds it.
Before the REPL starts, a missing or stale `.olean` is built. Run with
`python3 tests/test_num_bounds.py` (or pytest); needs no Lean and no API key.
The Lean side is tested by `lean/AFTD/Tactic/NumBoundsTest.lean`.
"""

from __future__ import annotations

import os
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd import gitsync  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.kb.store import Node  # noqa: E402
from aftd.lean import LeanEnv  # noqa: E402
from aftd.lean.env import LeanError, TACTIC_MODULES, tactic_imports  # noqa: E402

FAILS = 0
MOD = "AFTD.Tactic.NumBounds"


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def node(name: str, proof: str) -> Node:
    return Node(id=f"id_{name}", name=name, kind="theorem", topic="information",
                statement=f"theorem {name} : √2 < 1.4143", proof=proof,
                informal="An inequality.")


def project(d: Path, with_tactic: bool) -> Config:
    cfg = Config()
    cfg.lean_dir = str(d / "lean")
    (d / "lean" / "AFTD" / "Kb").mkdir(parents=True, exist_ok=True)
    if with_tactic:
        t = d / "lean" / "AFTD" / "Tactic"
        t.mkdir(parents=True, exist_ok=True)
        (t / "NumBounds.lean").write_text("import AFTD.Prelude\n")
    return cfg


def main() -> int:
    print("which sources need the tactic module")
    check("num_ineq is recognised", tactic_imports(":= by\n  num_ineq") == [MOD])
    check("num_bounds with a precision is recognised",
          tactic_imports(":= by\n  num_bounds 30\n  linarith") == [MOD])
    check("a name that merely contains the word is not",
          tactic_imports(":= my_num_ineq_lemma num_bounds_aux") == [])
    check("a proof without them needs nothing", tactic_imports(":= by norm_num") == [])
    check("the module is registered", MOD in TACTIC_MODULES)

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        cfg = project(d, with_tactic=True)
        env = LeanEnv(cfg)

        print("\nnode modules")
        uses = env.node_text(node("uses_it", ":= by\n  num_ineq"), [])
        head = [l for l in uses.splitlines() if l.startswith("import ")]
        check("a node using num_ineq imports the tactic module, after the prelude",
              head == ["import AFTD.Prelude", f"import {MOD}"], str(head))
        plain = env.node_text(node("plain", ":= by norm_num"), [])
        check("any other node is written as before: the prelude only",
              [l for l in plain.splitlines() if l.startswith("import ")] == ["import AFTD.Prelude"],
              plain)
        with_dep = env.node_text(node("dep", ":= by\n  num_bounds\n  linarith"), ["plain"])
        check("with its dependencies' imports kept",
              f"import {MOD}" in with_dep and "import AFTD.Kb.Plain" in with_dep, with_dep)

        print("\nthe root and the REPL")
        root = env.regenerate_root(["plain"]).read_text()
        check("the root imports the tactic module right after the prelude",
              root.startswith(f"import AFTD.Prelude\nimport {MOD}\n"), root)
        prelude = env.pool._kwargs["prelude_imports"]
        check("the REPL imports it at startup", prelude == ["Mathlib", MOD], str(prelude))
        theirs = "import AFTD.Prelude\n\n-- unclassified\nimport AFTD.Kb.Plain\nimport AFTD.Kb.Other\n"
        merged = gitsync.merge_imports(theirs, root, theirs)
        check("a merge of the root keeps it", f"import {MOD}\n" in merged, merged)

        print("\nbuilding the module before the REPL needs it")
        calls = []
        env.lake_build = lambda targets, timeout=None: (calls.append(list(targets)) or (True, ""))
        env.build_tactics()
        check("a missing .olean is built", calls == [[MOD]], str(calls))
        env.build_tactics()
        check("once per process", calls == [[MOD]], str(calls))

        olean = env.olean_path(MOD)
        olean.parent.mkdir(parents=True, exist_ok=True)
        olean.write_text("")
        src = env.module_source(MOD)
        past = time.time() - 100
        os.utime(src, (past, past))
        env2 = LeanEnv(cfg)
        calls2 = []
        env2.lake_build = lambda targets, timeout=None: (calls2.append(list(targets)) or (True, ""))
        env2.build_tactics()
        check("an up-to-date .olean is not rebuilt", calls2 == [], str(calls2))
        os.utime(src, None)
        os.utime(olean, (past, past))
        env3 = LeanEnv(cfg)
        calls3 = []
        env3.lake_build = lambda targets, timeout=None: (calls3.append(list(targets)) or (True, ""))
        env3.build_tactics()
        check("a source newer than its .olean is rebuilt", calls3 == [[MOD]], str(calls3))
        env4 = LeanEnv(cfg)
        olean.unlink()
        env4.lake_build = lambda targets, timeout=None: (False, "error: boom")
        try:
            env4.build_tactics()
            check("a failed build stops the start", False)
        except LeanError as e:
            check("a failed build stops the start, with lake's output", "boom" in str(e), str(e))

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        cfg = project(d, with_tactic=False)
        env = LeanEnv(cfg)
        print("\na Lean project without the module")
        check("the REPL imports what it always did", env.pool._kwargs["prelude_imports"] == ["Mathlib"])
        check("the root does not import it",
              f"import {MOD}" not in env.regenerate_root(["plain"]).read_text())
        calls = []
        env.lake_build = lambda targets, timeout=None: (calls.append(list(targets)) or (True, ""))
        env.build_tactics()
        check("nothing is built", calls == [])

    print("\nthis repository")
    check("the tactic module exists", (ROOT / "lean" / "AFTD" / "Tactic" / "NumBounds.lean").is_file())
    check("the root AFTD.lean imports it",
          f"import {MOD}\n" in (ROOT / "lean" / "AFTD.lean").read_text())
    sys.path.insert(0, str(ROOT / "scripts"))
    import publish  # noqa: E402
    check("publish mirrors it", "AFTD/Tactic/NumBounds.lean" in publish.LEAN_FILES)
    from aftd.agents.prompts import PROVER_SYSTEM  # noqa: E402
    check("the Prover is told about num_ineq", "num_ineq" in PROVER_SYSTEM)
    for f in ("daily_claude_prove.md", "daily_claude_state.md"):
        check(f"{f} mentions num_ineq", "num_ineq" in (ROOT / "scripts" / f).read_text())

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


def test_num_bounds_integration() -> None:
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
