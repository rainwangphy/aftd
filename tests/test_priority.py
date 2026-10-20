"""The Prover's order: the statement that brings the most valuable goal
closest to done goes first. No Lean and no API key needed."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import OpenProblems, Store
from aftd.kb.priority import rank

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label
          + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-priority-"))
    store = Store(tmp / "kb.sqlite3")
    ops = OpenProblems(store)

    def node(name, *, deps=(), attempts=0, **meta):
        n = store.add_node(name=name, kind="theorem", topic="graph_theory",
                           statement=f"theorem {name} : True", status="stated", meta=meta)
        for d in deps:
            store.add_edge(store.by_name(d).id, n.id)
        if attempts:
            store.update(n.id, attempts=attempts)
        return n

    def entry(title, interest):
        return ops.add(title=title, statement="Is it so? " * 4, origin="stated",
                       topic="graph_theory", interest=interest)

    # An entry's statement two lemmas from done; a partial result one lemma
    # from done; an unlinked goal one lemma from done; an interesting entry's
    # statement ready itself; a lemma that failed twice under another goal.
    node("lemma_a")
    node("lemma_b")
    node("op1_statement", deps=["lemma_a", "lemma_b"])
    node("lemma_c")
    node("op2_partial", deps=["lemma_c"])
    node("lemma_d")
    node("plain_goal", deps=["lemma_d"])
    node("op3_statement")
    node("lemma_e", attempts=2)
    node("other_goal", deps=["lemma_e"])
    p1, p2, p3 = entry("One", 3), entry("Two", 3), entry("Three", 5)
    ops.link(p1.id, "op1_statement", "statement")
    ops.link(p2.id, "op2_partial", "partial")
    ops.link(p3.id, "op3_statement", "statement")

    got = [n.name for n in store.ready_to_prove()]
    check("ready: the leaves only", sorted(got) == sorted(
        ["lemma_a", "lemma_b", "lemma_c", "lemma_d", "op3_statement", "lemma_e"]), str(got))
    check("an interesting entry's statement, ready itself, goes first", got[0] == "op3_statement",
          str(got))
    check("then the lemmas of an entry's statement (3 / 3 left), before a partial result's "
          "(1.5 / 2 left) and a plain goal's (1 / 2 left)",
          got[1:5] == ["lemma_a", "lemma_b", "lemma_c", "lemma_d"], str(got))
    check("a lemma that failed twice goes last", got[-1] == "lemma_e", str(got))

    # A partial result whose advance says what it adds is worth more.
    n = store.by_name("op2_partial")
    store.update(n.id, meta={**n.meta, "advance": "beyond the paper"})
    got = [n.name for n in store.ready_to_prove()]
    check("with an advance, a partial result one lemma away (2 / 2) ties an entry two away (3 / 3): the older goes first",
          got.index("lemma_c") > got.index("lemma_a"), str(got))
    node("lemma_f")
    node("lemma_g", deps=["lemma_f"])
    node("lemma_h", deps=["lemma_g"])
    s = store.by_name("op1_statement")
    store.add_edge(store.by_name("lemma_h").id, s.id)
    got = [n.name for n in store.ready_to_prove()]
    check("a goal further from done ranks its lemmas lower (3 / 6 left < 2 / 2 left)",
          got.index("lemma_c") < got.index("lemma_a"), str(got))

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
