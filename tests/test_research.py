"""Which proved theorems are research-level results (aftd/kb/research.py).

Run with `python3 tests/test_research.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import OpenProblems, Store  # noqa: E402
from aftd.kb.research import candidates, problem_links, research_note  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def main() -> int:
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    ops = OpenProblems(store)

    def node(name: str, meta: dict | None = None, kind: str = "theorem", status: str = "proved"):
        return store.add_node(name=name, kind=kind, topic="t", statement=f"theorem {name} : True",
                              status=status, meta=meta or {})

    p = ops.add(title="Is every widget blue?", statement="Is every widget blue? " * 4,
                origin="stated", quote="Is every widget blue")
    q = ops.add(title="Are gadgets red?", statement="Are gadgets red? " * 4, origin="stated",
                quote="Are gadgets red")
    settles, refutes = node("widgets_blue"), node("not_gadgets_red")
    small, marked = node("widgets_blue_three"), node("widgets_blue_ten")
    store.update(marked.id, meta={"advance": "the paper stops at five widgets."})
    marked = store.get(marked.id)
    definition = node("widget_colour", kind="def")
    unproved = node("widgets_blue_four", status="stated")
    ops.link(p.id, settles.name, "statement")
    ops.link(q.id, refutes.name, "negation")
    for n in (small, marked, unproved):
        ops.link(p.id, n.name, "partial")
    ops.link(p.id, definition.name, "definition")
    posed = node("posed_question", {"provenance": "original", "delta": "four colours become five",
                                    "source": "arXiv:2601.00001, Theorem 2"})
    textbook = node("textbook_variant", {"provenance": "original", "delta": "det becomes perm",
                                         "source": "folklore; Mathlib.LinearAlgebra"})
    lemma = node("a_step", {"provenance": "lemma"})
    thread = node("thread_rung", {"thread": "RT-1"})
    links = problem_links(ops)

    check("proving an entry's statement settles it",
          research_note(settles, links) == f"settles {p.ref} (Is every widget blue?)")
    check("proving its negation refutes it", research_note(refutes, links).startswith(f"refutes {q.ref}"))
    check("a posed question answered says what it varies",
          research_note(posed, links) == "a new question answered: four colours become five")
    check("a question posed from a textbook fact is not research-level",
          research_note(textbook, links) == "")
    check("a partial result with an advance says what is new",
          research_note(marked, links) == "the paper stops at five widgets")
    check("a partial result without one is not research-level", research_note(small, links) == "")
    check("nor a lemma, a definition or an unproved statement",
          not any(research_note(n, links) for n in (lemma, definition, unproved)))
    got = [n.name for n in candidates(store.nodes(), links)]
    check("the candidates: unmarked proved partial results and threads' theorems",
          sorted(got) == ["thread_rung", "widgets_blue_three"], str(got))

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
