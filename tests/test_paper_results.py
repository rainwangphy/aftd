"""Results the papers prove: the list the scout records them in, and the
passages it reads them from.

Run with `python3 tests/test_paper_results.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import OpenProblems, PaperResults, Store  # noqa: E402
from aftd.search.feeds import theorem_passages  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


PAPER = (
    "### Abstract\nWe study cake cutting.\n\n"
    + "Background. " * 50
    + "\n### Theorem 1.1 . \nEvery instance with two agents has an envy-free division.\n"
    + "Proof. Cut and choose. " * 80
    + "\nAs [ 3 , Theorem 6.1] shows, nothing more is needed.\n"
    + "\n### Lemma 3.2 . \nThe cut point is unique.\n"
    + "Proof. By continuity. " * 10
)


def main() -> int:
    store = Store(Path(tempfile.mkdtemp(prefix="aftd-results-")) / "kb.sqlite3")
    prs = PaperResults(store)
    common = dict(source="arXiv:2610.00001", source_title="Cutting", quote="q", proof_sketch="s",
                  topic="fair_division")
    a = prs.add(title="Two agents", statement="s", location="Theorem 1.1", tractability=4,
                interest=5, **common)
    time.sleep(0.01)
    b = prs.add(title="Unique cut", statement="s", location="Lemma 3.2", tractability=5,
                interest=2, **common)
    check("a result is PR-n", a.ref == f"PR-{a.id}" and prs.get(a.ref).title == "Two agents")
    check("the same theorem of the same paper is a duplicate",
          prs.duplicate_of(title="other", source="arXiv:2610.00001", location="theorem 1.1") == a)
    check("the most promising come first (tractable and central)",
          [r.title for r in prs.targets()] == ["Two agents", "Unique cut"])
    check("results are not on the open-problem list", OpenProblems(store).all() == [])

    n = store.add_node(name="cut_and_choose_envy_free", kind="theorem", topic="fair_division",
                       statement="theorem cut_and_choose_envy_free : True", status="stated")
    prs.link(a.id, n.name)
    check("a stated result is stated, and no longer a target",
          prs.effective_status(prs.get(a.id)) == "stated" and prs.targets() == [prs.get(b.id)])
    store.update(n.id, status="proved")
    check("a proved node proves it", prs.effective_status(prs.get(a.id)) == "proved")
    store.update(n.id, status="rejected")
    check("a rejected node leaves it open again", prs.effective_status(prs.get(a.id)) == "open")
    prs.set_status(b.id, "dropped", "needs measure theory")
    check("a dropped result is not a target", prs.get(b.id).ref not in [r.ref for r in prs.targets()])

    p = theorem_passages(PAPER)
    check("the theorems' passages start at their headings, not at a citation of another paper's",
          p.count("[chars") == 2 and "### Theorem 1.1" in p and "### Lemma 3.2" in p, p[:200])
    check("no theorem, no passages", theorem_passages("Just prose. " * 100) == "")
    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
