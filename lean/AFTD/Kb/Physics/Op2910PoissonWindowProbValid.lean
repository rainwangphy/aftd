import AFTD.Prelude

/-!
# op_2910_poisson_window_prob_valid

Topic: quantum_mechanics   Node: 7181ee76fee1

Provenance: original. Related work: OP-2910

For any nonnegative defect parameter c ≥ 0, the scaling success probability 1 - c/m^2 is a valid probability in [0, 1] for all sufficiently large m.
-/

/-- For any c ≥ 0, 1 - c/m^2 lies in the unit interval [0, 1] for all sufficiently large m. -/
theorem op_2910_poisson_window_prob_valid (c : ℝ) (hc : 0 ≤ c) :
    ∃ M : ℕ, ∀ m ≥ M, 0 ≤ 1 - c / (m : ℝ) ^ 2 ∧ 1 - c / (m : ℝ) ^ 2 ≤ 1 := by
  obtain ⟨M, hM⟩ := exists_nat_ge (c + 1)
  use M
  intro m hm
  have hm_c : c + 1 ≤ (m : ℝ) := by
    calc c + 1 ≤ (M : ℝ) := hM
    _ ≤ (m : ℝ) := Nat.cast_le.mpr hm
  have hm1 : 1 ≤ (m : ℝ) := by linarith
  have hm_sq_pos : 0 < (m : ℝ) ^ 2 := by positivity
  have hmc : c ≤ (m : ℝ) ^ 2 := by nlinarith
  constructor
  · rw [sub_nonneg, div_le_one hm_sq_pos]
    exact hmc
  · rw [sub_le_self_iff]
    exact div_nonneg hc (by positivity)
