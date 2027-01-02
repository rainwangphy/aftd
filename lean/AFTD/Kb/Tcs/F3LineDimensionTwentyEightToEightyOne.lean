import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineDimensionConjecture
import AFTD.Kb.Tcs.F3MaxLines

/-!
# f3_line_dimension_twenty_eight_to_eighty_one

Topic: combinatorics   Node: 0089db772f9e

Provenance: formalization of a published result. Source: arXiv:2612.49715 ("Kaplan's conjecture on lines in F_3^n for at most 27 points: a machine-verified proof with AIProver"), Sec. 6, paragraph 2

For every integer m such that 28 ≤ m and m ≤ 81, and every integer n ≥ 5, the maximum number of lines among m points of (ℤ/3ℤ)^n, f3_max_lines n m, equals the maximum number of lines among m points of (ℤ/3ℤ)^4, f3_max_lines 4 m.
-/

/-- For 28 ≤ m ≤ 81 and n ≥ 5, the maximum line count of m points in ternary n-space equals that in dimension 4. -/
theorem f3_line_dimension_twenty_eight_to_eighty_one (m n : ℕ) (hm_ge : 28 ≤ m) (hm_le : m ≤ 81) (hn : 5 ≤ n) : f3_max_lines n m = f3_max_lines 4 m := by
  have h1 : Nat.clog 3 m ≤ 4 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 3)]
    exact le_trans hm_le (by decide)
  have h2 : 3 < Nat.clog 3 m := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 3)]
    exact lt_of_lt_of_le (by decide : 3 ^ 3 < 28) hm_ge
  have hclog : Nat.clog 3 m = 4 := by omega
  have h := f3_line_dimension_conjecture m n (by omega) (by omega)
  rw [hclog] at h
  exact h
