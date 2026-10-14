"""New questions are posed where the research material is, not in the thinnest topic.

Run with `python3 tests/test_research_topic.py` (no Lean, no API).
"""

from __future__ import annotations

import sys
import tempfile
import time
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import OpenProblems, Store
from aftd.kb.paper_results import PaperResults
from aftd.orchestrator import Orchestrator, RunState

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def main() -> int:
    cfg = Config()
    cfg.db_path = Path(tempfile.mkdtemp()) / "kb.sqlite3"
    store = Store(cfg.db_path)
    for t in ("graphs", "games", "crypto"):
        store.upsert_topic(t, domain="tcs")
    problems, results = OpenProblems(store), PaperResults(store)
    o = types.SimpleNamespace(store=store, problems=problems, paper_results=results, cfg=cfg,
                              domains=["tcs"], state=RunState())
    o.RESULT_FRESH_DAYS, o.RECENT_BATCH_DAYS = Orchestrator.RESULT_FRESH_DAYS, Orchestrator.RECENT_BATCH_DAYS
    o.recent_proposer_topics = lambda: Orchestrator.recent_proposer_topics(o)
    o.pick_topic = lambda: "by coverage"
    pick = lambda: Orchestrator.pick_research_topic(o)

    check("no material anywhere: the coverage choice", pick() == "by coverage", pick())
    for i in range(3):
        problems.add(title=f"g{i}", statement="?", origin="stated", topic="graphs", tractability=3)
    problems.add(title="hopeless", statement="?", origin="stated", topic="crypto", tractability=1)
    results.add(title="r", statement="a theorem", topic="games", source="arXiv:1", location="Thm 2")
    check("the topic with the most material wins", pick() == "graphs", pick())
    check("an open problem nobody can attack is not material", pick() != "crypto")
    store.log("proposer", "batch", None, topic="graphs")
    check("a batch in the past week divides a topic down", pick() == "games", pick())
    with store.tx() as c:
        c.execute("UPDATE events SET ts=? WHERE kind='batch'", (time.time() - 8 * 86400,))
    check("an older batch does not", pick() == "graphs", pick())
    old = results.add(title="old", statement="x", topic="crypto")
    with store.tx() as c:
        c.execute("UPDATE paper_results SET found_at=? WHERE id=?", (time.time() - 40 * 86400, old.id))
    check("a paper result read long ago is not fresh material",
          Orchestrator.pick_research_topic(o) == "graphs")
    text = Orchestrator.paper_results_for(o, "games")
    check("the Proposer is shown the topic's paper results, with where they are",
          "PR-1 (arXiv:1, Thm 2)" in text and "a theorem" in text, text)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
