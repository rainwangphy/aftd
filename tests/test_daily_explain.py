"""The daily explain step: several workers, each theorem explained exactly once.

Lean and the model are stubs; the store is real. Run with
`python3 tests/test_daily_explain.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import sys
import tempfile
import threading
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

import aftd.daily as daily_mod  # noqa: E402
import aftd.lean as lean_mod  # noqa: E402
import aftd.llm as llm_mod  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.daily import Daily  # noqa: E402
from aftd.kb import Store  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


class StubEnv:
    preludes: list[list[str]] = []

    def __init__(self, cfg, **kw):
        StubEnv.preludes.append(list(cfg.prelude_imports))

    def ensure_ready(self):
        pass

    def shutdown(self):
        pass


class StubIt:
    ok, grounding = True, "goals"

    def to_meta(self):
        return {"summary": "stub"}


class StubInterpreter:
    calls: list[str] = []
    threads: set[int] = set()
    lock = threading.Lock()

    def __init__(self, *a, **kw):
        pass

    def explain(self, node):
        time.sleep(0.02)  # long enough for the workers to overlap
        with StubInterpreter.lock:
            StubInterpreter.calls.append(node.name)
            StubInterpreter.threads.add(threading.get_ident())
        return StubIt()


def run(compiled: bool, n_nodes: int, workers: int, leftovers: int = 0):
    tmp = Path(tempfile.mkdtemp(prefix="aftd-explain-"))
    cfg = Config()
    cfg.root = tmp
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.explain_workers = workers
    store = Store(cfg.db_path)
    nodes = [
        store.add_node(name=f"t{i}", kind="theorem", topic="t",
                       statement=f"theorem t{i} : True", proof=":= trivial",
                       status="proved", meta={"daily": "2026-10-06"})
        for i in range(n_nodes + leftovers)
    ]
    day = Daily(cfg, log=lambda m: None, publish=False, commit=False, day="2026-10-06")
    day.store = store
    day.t0 = time.time()
    day.proved_today = lambda: [store.get(n.id) for n in nodes[:n_nodes]]
    day.build_root = lambda: compiled
    StubInterpreter.calls, StubInterpreter.threads, StubEnv.preludes = [], set(), []
    day.explain_leftovers()
    return store, nodes, day


def main() -> int:
    daily_mod.Interpreter = StubInterpreter
    lean_mod.LeanEnv = StubEnv
    llm_mod.make_llm = lambda *a, **kw: object()

    store, nodes, day = run(compiled=True, n_nodes=10, workers=3)
    check("every theorem is explained", all(store.get(n.id).meta.get("interpretation") for n in nodes))
    check("each exactly once", sorted(StubInterpreter.calls) == sorted(n.name for n in nodes),
          str(StubInterpreter.calls))
    check("the report lists each once", sorted(day.report.explained) == sorted(n.name for n in nodes))
    check("three workers ran", len(StubEnv.preludes) == 3 and len(StubInterpreter.threads) > 1,
          f"{len(StubEnv.preludes)} envs, {len(StubInterpreter.threads)} threads")
    check("they start from the compiled knowledge base", StubEnv.preludes == [["AFTD"]] * 3,
          str(StubEnv.preludes))
    check("an event is logged per explanation",
          store.conn.execute("SELECT COUNT(*) FROM events WHERE kind='interpretation'").fetchone()[0] == 10)

    # When `lake build AFTD` fails, one worker replays (the real KnowledgeBase env).
    import aftd.kb as kb_mod

    class StubKB:
        def __init__(self, cfg):
            self.env = StubEnv(cfg)

    real_open = kb_mod.KnowledgeBase.open
    kb_mod.KnowledgeBase.open = classmethod(lambda cls, cfg, store, log=None: StubKB(cfg))
    try:
        store, nodes, day = run(compiled=False, n_nodes=4, workers=3)
    finally:
        kb_mod.KnowledgeBase.open = real_open
    check("without a compiled root, explain_replay_workers (3)", len(StubEnv.preludes) == 3,
          str(StubEnv.preludes))
    check("which replay from Mathlib", StubEnv.preludes == [["Mathlib"]] * 3, str(StubEnv.preludes))
    check("and still explains everything", all(store.get(n.id).meta.get("interpretation") for n in nodes))

    # Past vm.max_map_count the root is not even built.
    import aftd.lean.env as env_mod

    real_max = env_mod._max_map_count
    env_mod._max_map_count = lambda: 65530
    kb_mod.KnowledgeBase.open = classmethod(lambda cls, cfg, store, log=None: (_ for _ in ()).throw(
        AssertionError("built the root")))
    try:
        cfg = Config()
        cfg.root = Path(tempfile.mkdtemp(prefix="aftd-explain-"))
        cfg.db_path = cfg.root / "kb.sqlite3"
        cfg.repl_base_maps, cfg.repl_map_margin = 65530 - 3, 0
        st = Store(cfg.db_path)
        for i in range(4):
            st.add_node(name=f"u{i}", kind="theorem", topic="t", statement=f"theorem u{i} : True",
                        proof=":= trivial", status="proved")
        d = Daily(cfg, log=lambda m: None, publish=False, commit=False, day="2026-10-06")
        d.store = st
        check("past vm.max_map_count the root build is skipped", d.build_root() is False)
    finally:
        env_mod._max_map_count = real_max
        kb_mod.KnowledgeBase.open = real_open

    store, nodes, day = run(compiled=True, n_nodes=2, workers=3)
    check("no more workers than theorems", len(StubEnv.preludes) == 2, str(StubEnv.preludes))

    # An earlier day's theorem the explain step never reached is taken up.
    store, nodes, day = run(compiled=True, n_nodes=2, workers=1, leftovers=1)
    check("an earlier day's leftover is explained too",
          sorted(StubInterpreter.calls) == ["t0", "t1", "t2"], str(StubInterpreter.calls))

    # One that `aftd interpret` explained after the list was made is left alone.
    class Elsewhere(StubInterpreter):
        def explain(self, node):
            if node.name == "t0":
                other = self.store.get(self.ids["t1"])
                self.store.update(other.id, meta={**other.meta, "interpretation": {"summary": "elsewhere"}})
            return super().explain(node)

        def __init__(self, cfg, llm, store, **kw):
            self.store, self.ids = store, {n.name: n.id for n in store.nodes()}

    daily_mod.Interpreter = Elsewhere
    try:
        store, nodes, day = run(compiled=True, n_nodes=3, workers=1)
    finally:
        daily_mod.Interpreter = StubInterpreter
    check("one explained elsewhere meanwhile is skipped",
          sorted(StubInterpreter.calls) == ["t0", "t2"] and day.report.explained == ["t0", "t2"]
          and store.get(nodes[1].id).meta["interpretation"]["summary"] == "elsewhere",
          str(StubInterpreter.calls))

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


def test_main():
    """So pytest runs the script too (it has no test functions of its own)."""
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
