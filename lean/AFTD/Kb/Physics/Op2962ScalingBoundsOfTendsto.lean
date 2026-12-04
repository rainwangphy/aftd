import AFTD.Prelude

/-!
# op_2962_scaling_bounds_of_tendsto

Topic: quantum_mechanics   Node: 420531a46eae

Provenance: helper lemma. folklore

For any sequence p : ℕ → ℝ and constant c^* > 0, if m^2 * (1 - p m) converges to c^* as m → ∞, then there exist constants 0 < a < b such that for all sufficiently large m, a * m^(-2) ≤ 1 - p m and 1 - p m ≤ b * m^(-2).
-/

open Topology in
/-- Asymptotic convergence of scaled defect parameters implies order-of-magnitude scaling bounds. -/
theorem op_2962_scaling_bounds_of_tendsto (p : ℕ → ℝ) (c_star : ℝ) (hc : 0 < c_star)
    (h_lim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ 2 * (1 - p m)) Filter.atTop (nhds c_star)) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∃ M : ℕ, ∀ m ≥ M,
      a * (m : ℝ) ^ (- (2 : ℝ)) ≤ 1 - p m ∧ 1 - p m ≤ b * (m : ℝ) ^ (- (2 : ℝ)) := by
  have hε : 0 < c_star / 2 := by linarith
  rw [Metric.tendsto_atTop] at h_lim
  obtain ⟨N, hN⟩ := h_lim (c_star / 2) hε
  refine ⟨c_star / 2, 2 * c_star, by linarith, by linarith, max N 1, fun m hm => ?_⟩
  obtain ⟨hmN, hm1⟩ := max_le_iff.mp hm
  have hdist := hN m hmN
  rw [Real.dist_eq, abs_lt] at hdist
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  have h_rpow : (m : ℝ) ^ (- (2 : ℝ)) = ((m : ℝ) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hm0), Real.rpow_two]
  rw [h_rpow]
  constructor
  · rw [mul_inv_le_iff₀ hm2]
    linarith
  · rw [le_mul_inv_iff₀ hm2]
    linarith
