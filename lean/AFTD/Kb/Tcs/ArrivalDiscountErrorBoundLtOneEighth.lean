import AFTD.Prelude

/-!
# arrival_discount_error_bound_lt_one_eighth

Topic: algorithms   Node: 0f025cba5e38

Provenance: helper lemma. arXiv:2611.33785, Lemma 2.2 proof

For any natural number M with 1 ≤ M, the quantity M * (M - 1) / (8 * M^2) is strictly less than 1 / 8.
-/

/-- M * (M - 1) / (8 * M^2) < 1/8 for any positive integer M. -/
theorem arrival_discount_error_bound_lt_one_eighth (M : ℕ) (hM : 1 ≤ M) :
    ((M : ℝ) * ((M : ℝ) - 1)) / (8 * (M : ℝ) ^ 2) < 1 / 8 := by
  have hMpos : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < 8 * (M:ℝ)^2)]
  have h : (M:ℝ) - 1 < (M:ℝ) := by linarith
  nlinarith [h, hMpos, sq_nonneg ((M:ℝ) - 1)]
