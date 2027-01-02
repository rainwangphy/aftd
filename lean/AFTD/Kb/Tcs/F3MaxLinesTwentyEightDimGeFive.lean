import AFTD.Prelude
import AFTD.Kb.Tcs.F3MaxLinesTwentyEight
import AFTD.Kb.Tcs.F3MaxLines

/-!
# f3_max_lines_twenty_eight_dim_ge_five

Topic: combinatorics   Node: 30699ee385b2

Provenance: formalization of a published result. Source: arXiv:2612.49715 ("Kaplan's conjecture on lines in F_3^n for at most 27 points: a machine-verified proof with AIProver"), Sec. 6, paragraph 2

For every integer n ≥ 5, the maximum number of lines among 28 points of (ℤ/3ℤ)^n equals the maximum number of lines among 28 points of (ℤ/3ℤ)^4.
-/

/-- For n ≥ 5, the maximum line count of 28 points in ternary n-space equals that in dimension 4. -/
theorem f3_max_lines_twenty_eight_dim_ge_five (n : ℕ) (hn : 5 ≤ n) : f3_max_lines n 28 = f3_max_lines 4 28 := by
  rw [f3_max_lines_twenty_eight n (by omega), f3_max_lines_twenty_eight 4 (by omega)]
