import AFTD.Prelude
import AFTD.Kb.Tcs.NatPowThreeLeThreePow

/-!
# nat_le_three_rpow_div_three

Topic: data_structures   Node: 9e4dd045b21e

Provenance: helper lemma. folklore

For every positive integer x, x is at most 3^(x/3) as real numbers.
-/

/-- For any positive integer x, x ≤ 3^(x/3). -/
theorem nat_le_three_rpow_div_three (x : ℕ) (hx : 1 ≤ x) : (x : ℝ) ≤ (3 : ℝ) ^ ((x : ℝ) / 3) := by
  have h : (x : ℝ) ^ 3 ≤ (3 : ℝ) ^ x := by
    exact_mod_cast nat_pow_three_le_three_pow x hx
  have h3 : ((3 : ℝ) ^ ((x : ℝ) / 3)) ^ (3 : ℝ) = (3 : ℝ) ^ (x : ℝ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  have hxnonneg : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ (3 : ℝ) ^ ((x : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
  have h' : (x : ℝ) ^ (3 : ℝ) ≤ ((3 : ℝ) ^ ((x : ℝ) / 3)) ^ (3 : ℝ) := by
    rw [h3]
    simpa [Real.rpow_natCast] using h
  exact (Real.rpow_le_rpow_iff hxnonneg hy (by norm_num : (0 : ℝ) < 3)).mp h'
