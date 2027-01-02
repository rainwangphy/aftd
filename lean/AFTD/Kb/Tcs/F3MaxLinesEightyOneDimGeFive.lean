import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineDimensionConjecture
import AFTD.Kb.Tcs.F3MaxLines

/-!
# f3_max_lines_eighty_one_dim_ge_five

Topic: combinatorics   Node: ab96208a1e93

Provenance: formalization of a published result. Source: arXiv:2612.49715 ("Kaplan's conjecture on lines in F_3^n for at most 27 points: a machine-verified proof with AIProver"), Sec. 6, paragraph 2

For every integer n ≥ 5, the maximum number of lines among 81 points of (ℤ/3ℤ)^n equals the maximum number of lines among 81 points of (ℤ/3ℤ)^4.
-/

/-- For n ≥ 5, the maximum line count of 81 points in ternary n-space equals that in dimension 4. -/
theorem f3_max_lines_eighty_one_dim_ge_five (n : ℕ) (hn : 5 ≤ n) : f3_max_lines n 81 = f3_max_lines 4 81 :=
  f3_line_dimension_conjecture 81 n (by decide) (Nat.le_of_succ_le hn)
