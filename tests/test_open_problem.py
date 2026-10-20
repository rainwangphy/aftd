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
from aftd.kb import Store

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
    queue = [n.name for n in store.ready_to_prove()]
    # Ranked like any statement (kb/priority.py): neither linked to a list
    # entry nor further from done, so the older goes first.
    check("an open problem is ranked by the same rule as the ordinary nodes",
          queue.index("open_target") < queue.index("plain_target"), str(queue))

    check("reject reports an open problem as parked", kb.reject(open_node, "out of reach") is False)
    fresh = store.get(open_node.id)
    check("a parked open problem is stuck, not rejected", fresh.status == "stuck")
    check("it is marked parked", fresh.meta.get("parked") is True)
    check("its Lean module is left alone", "open_target" not in removed)
    check("a parked open problem leaves the prove queue",
          open_node.id not in {n.id for n in store.ready_to_prove()})

    vacuous = add("vacuous_target", {"open_problem": True})
    check("an open problem's statement that is wrong as stated is rejected, not parked",
          kb.reject(vacuous, "vacuous: true at n = 0") is True
          and store.get(vacuous.id).status == "rejected")

    check("reject reports an ordinary node as rejected", kb.reject(plain, "wrong") is True)
    check("an ordinary node is rejected", store.get(plain.id).status == "rejected")

    # The Manager may mark a piece of an open problem open, and nothing else.
    from aftd.agents.manager import Manager
    from aftd.config import ModelSpec
    from aftd.kb import AddResult

    def add_declaration(**kw):
        n = store.add_node(
            name=kw["name"], kind=kw["kind"], topic=kw["topic"],
            statement=kw["statement"], status="stated", meta=kw.get("meta") or {},
        )
        return AddResult(True, node=n)

    stub_kb = types.SimpleNamespace(add_declaration=add_declaration)
    mgr = Manager(Config(), ModelSpec(), None, store, stub_kb, None)
    mgr._parent = store.get(open_node.id)
    mgr._default_topic = "t"
    lemma = {"name": "half_a", "kind": "theorem", "informal": "a half",
             "statement": "theorem half_a : True", "open_problem": True}
    out = mgr._add_lemma(dict(lemma))
    half = store.by_name("half_a")
    check("a piece of an open problem can be marked open",
          not out.is_error and half is not None and half.meta.get("open_problem") is True)

    mgr._parent = store.get(plain.id)
    out = mgr._add_lemma({**lemma, "name": "half_b"})
    check("marking a piece of an ordinary node open is refused",
          out.is_error and store.by_name("half_b") is None)

    from aftd.kb.open_problems import StatingPass
    sp = StatingPass(Path(tempfile.mkdtemp()) / "stating.json")
    t = 1_000_000.0
    check("no pass on record: nothing to wait for", not sp.running(t) and sp.cutoff(t) == t)
    sp.mark("start", t)
    check("while Claude Code states, the lane waits", sp.running(t + 3600))
    check("and not forever if `done` is never marked", not sp.running(t + 4 * 3600))
    sp.mark("done", t + 7200)
    check("after the pass, it takes only what the pass saw",
          not sp.running(t + 7300) and sp.cutoff(t + 7300) == t)
    check("a pass two days old holds nothing back", sp.cutoff(t + 40 * 3600) == t + 40 * 3600)

    from aftd.kb.paper_results import PaperResults
    prs = PaperResults(store)
    r1 = prs.add(title="Main theorem", statement="Every x is y.", source="arXiv:2610.00001")
    r2 = prs.add(title="Lemma 2", statement="Some z.", source="arXiv:2610.00001")
    prs.update_meta(r2.id, formalize_tries=2)
    check("the formalize lane skips a paper result tried twice",
          [r.ref for r in prs.targets(max_tries=2)] == [r1.ref])
    check("and one Claude Code has not seen yet", prs.targets(max_tries=2, found_before=0.0) == [])
    check("Claude Code's own list still shows both", len(prs.targets()) == 2)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
