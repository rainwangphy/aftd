"""An original theorem says what known result it varies, along which axis.

Run with `python3 tests/test_questions.py` (no Lean: the implication probe is a
stub that answers as told).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import Store
from aftd.kb.questions import check_axis, needs_axis

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def main() -> int:
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    store.add_node(name="ef1_exists_additive", kind="theorem", topic="t", status="proved",
                   statement="theorem ef1_exists_additive (n : ℕ) : n ≤ n + 1")
    store.add_node(name="Alloc", kind="def", topic="t", status="proved", statement="def Alloc : Type")
    gone = store.add_node(name="old_result", kind="theorem", topic="t", status="rejected",
                          statement="theorem old_result : True")
    answers: dict[tuple[str, str], str] = {}

    def implies(a, g, hb=0):
        return answers.get((a.split()[1] if " " in a else a, g.split()[1] if " " in g else g), "unknown")

    env = types.SimpleNamespace(implies=implies, name_is_free=lambda n: n != "Nat.le_succ")
    kb = types.SimpleNamespace(store=store, env=env, cfg=Config(), log=lambda m: None)
    stmt = "theorem ef1_exists_submod (n : ℕ) : n ≤ n + 2"

    def run(item, meta=None):
        meta = {"provenance": "original", **(meta or {})}
        why = check_axis(kb, name="x", kind="theorem", statement=item.get("statement", stmt),
                         item=item, meta=meta)
        return why, meta

    print("[1] who has to say it")
    check("an original theorem", needs_axis("theorem", {"provenance": "original"}))
    check("not a literature one", not needs_axis("theorem", {"provenance": "literature"}))
    check("not a piece of an open problem",
          not needs_axis("theorem", {"provenance": "original", "open_problem_id": 3}))
    check("not a refutation", not needs_axis("theorem", {"provenance": "original", "refutes": "x"}))
    check("not a definition", not needs_axis("def", {"provenance": "original"}))

    print("\n[2] the three fields")
    why, _ = run({})
    check("all missing: refused, naming them", "axis" in why and "baseline" in why and "delta" in why, why)
    why, _ = run({"axis": "sideways", "baseline": "ef1_exists_additive", "delta": "x"})
    check("an unknown axis is refused", "axis" in why, why)
    why, meta = run({"axis": "new_assumption", "baseline": "arXiv:2601.01234 Thm 3",
                     "delta": "submodular instead of additive valuations"})
    check("a cited baseline is accepted, unprobed", why == "" and "not probed" in meta.get("axis_check", ""), why)
    check("and the fields are recorded", meta.get("axis") == "new_assumption" and meta.get("delta"))
    why, _ = run({"axis": "new_setting", "baseline": "no_such_node", "delta": "x"})
    check("an identifier that names nothing is refused", "neither" in why, why)
    why, _ = run({"axis": "new_setting", "baseline": "old_result", "delta": "x"})
    check("a retired baseline is refused", "retired" in why, why)
    why, meta = run({"axis": "new_setting", "baseline": "Alloc", "delta": "x"})
    check("a definition as baseline is not probed", why == "" and "definition" in meta["axis_check"], why)

    print("\n[3] what Lean says about the relation")
    base = {"baseline": "ef1_exists_additive", "delta": "n + 2 instead of n + 1"}
    answers[("ef1_exists_additive", "ef1_exists_submod")] = "yes"
    why, _ = run({"axis": "new_assumption", **base})
    check("a corollary of the baseline is refused", "corollary" in why, why)
    why, _ = run({"axis": "stronger_result", **base})
    check("a 'stronger' result the baseline implies is refused", "not stronger" in why, why)
    answers.clear()
    answers[("ef1_exists_submod", "ef1_exists_additive")] = "yes"
    why, meta = run({"axis": "stronger_result", **base})
    check("a strengthening Lean confirms is verified", why == "" and "verified stronger" in meta["axis_check"], why)
    answers.clear()
    why, meta = run({"axis": "stronger_result", **base})
    check("one Lean cannot settle goes in, flagged", why == "" and "unverified" in meta["axis_check"], why)
    why, meta = run({"axis": "new_setting", "baseline": "Nat.le_succ", "delta": "x"})
    check("a Mathlib constant is a baseline too", why == "" and meta.get("axis_check"), why)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
