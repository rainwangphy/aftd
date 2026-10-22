"""The day's summary: refused when it strays from its material.

Run with `python3 tests/test_digest.py` (no Lean, no API key).
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.digest import check_digest

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"  ({detail})" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def main() -> int:
    names, arxiv = {"zero_sum_w_two", "cubic_paley_graph_zmod_thirteen_achromatic_number"}, {"2610.19965"}
    good = ("Two list entries moved today: `zero_sum_w_two` gives w_r(2) = 2r + 1 for every r "
            "(arXiv:2610.19965), and the achromatic number of the cubic Paley graph on 13 "
            "vertices was found to reach the upper bound.")
    check("a summary from its material passes", check_digest(good, names, arxiv) == [],
          str(check_digest(good, names, arxiv)))
    check("an empty one is refused", check_digest("", names, arxiv) == ["the summary is empty"])
    check("a declaration outside the material is refused",
          any("not_ours" in x for x in check_digest(good + " Also `not_ours`.", names, arxiv)))
    check("an arXiv number outside the material is refused",
          any("2601.00001" in x for x in check_digest(good + " See arXiv:2601.00001.", names, arxiv)))
    check("a claim of importance is refused",
          any("breakthrough" in x for x in check_digest(good + " A breakthrough.", names, arxiv)))
    check("saying a paper asks a question is refused (OP-203)",
          any("who asks" in x for x in check_digest(
              "The question raised after Theorem 1 of arXiv:2610.19965 was answered.", names, arxiv)))
    check("a long one is refused",
          any("words" in x for x in check_digest(" ".join(["word"] * 150), names, arxiv)))
    check("one paragraph only",
          any("paragraph" in x for x in check_digest(good + "\n- a list", names, arxiv)))
    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILED")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
