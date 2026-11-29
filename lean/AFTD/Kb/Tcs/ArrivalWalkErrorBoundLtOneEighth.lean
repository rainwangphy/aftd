import AFTD.Prelude
import AFTD.Kb.Tcs.ArrivalDiscountErrorBoundLtOneEighth

/-!
# arrival_walk_error_bound_lt_one_eighth

Topic: algorithms   Node: e6e43a1c291c

Provenance: helper lemma. arXiv:2611.33785 Lemma 2.2

For any natural numbers M and T such that 1 ≤ M and T ≤ M, the quantity (1 - (1 - 1 / (4 * (M : ℝ)^2))) * ((T : ℝ) * ((T : ℝ) - 1) / 2) is strictly less than 1 / 8.
-/

/-- The discounted walk error bound (1 - q) * T * (T - 1) / 2 is strictly less than 1 / 8 when T ≤ M and 1 ≤ M with discount denominator 4 * M^2. -/
theorem arrival_walk_error_bound_lt_one_eighth (M T : ℕ) (hM : 1 ≤ M) (hT : T ≤ M) :
    (1 - (1 - 1 / (4 * (M : ℝ) ^ 2))) * ((T : ℝ) * ((T : ℝ) - 1) / 2) < 1 / 8 := by
  have h_eq : (1 - (1 - 1 / (4 * (M : ℝ) ^ 2))) * ((T : ℝ) * ((T : ℝ) - 1) / 2) =
      (T : ℝ) * ((T : ℝ) - 1) / (8 * (M : ℝ) ^ 2) := by ring
  rw [h_eq]
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hT_real : (T : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hT
  have h_num : (T : ℝ) * ((T : ℝ) - 1) ≤ (M : ℝ) * ((M : ℝ) - 1) := by
    rcases eq_or_ne T 0 with rfl | hT0
    · simp; nlinarith
    · have : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr (Nat.pos_iff_ne_zero.mpr hT0)
      nlinarith
  have h_den : 0 < 8 * (M : ℝ) ^ 2 := by positivity
  have h_le : (T : ℝ) * ((T : ℝ) - 1) / (8 * (M : ℝ) ^ 2) ≤ (M : ℝ) * ((M : ℝ) - 1) / (8 * (M : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right h_num (le_of_lt h_den)
  exact lt_of_le_of_lt h_le (arrival_discount_error_bound_lt_one_eighth M hM)
