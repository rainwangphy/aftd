import AFTD.Prelude
import AFTD.Kb.Tcs.F3MaxLines
import AFTD.Kb.Tcs.F3MaxLinesOneExtra

/-!
# f3_max_lines_twenty_eight

Topic: combinatorics   Node: 07328d18afb1

Provenance: helper lemma. Counting step for OP-4857, arXiv:2612.49715, Conjecture 1.1.

For every dimension n ≥ 4 the maximum line count of a 28-point ternary set is 117.
-/

theorem f3_max_lines_twenty_eight (n : ℕ) (hn : 4 ≤ n) :
    f3_max_lines n 28 = 117 := by
  have h : 6 * f3_max_lines n 28 = 702 :=
    f3_max_lines_one_extra (n := n) (d := 3) (by decide) hn
  omega
