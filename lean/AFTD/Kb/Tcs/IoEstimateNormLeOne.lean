import AFTD.Prelude
import AFTD.Kb.Tcs.IoEstimate

/-!
# io_estimate_norm_le_one

Topic: online_algorithms   Node: 55369e28cb15

Provenance: helper lemma. arXiv:2612.23967 Eq. 1

For any dimension d ≥ 1 and query point p in ℝ^d, the Euclidean norm of the IO estimate vector io_estimate(p) is at most 1.
-/

/-- The estimate vector has Euclidean norm at most 1 (arXiv:2612.23967, Eq. 1). -/
theorem io_estimate_norm_le_one {d : ℕ} (hd : 1 ≤ d) (p : EuclideanSpace ℝ (Fin d)) :
    ‖io_estimate hd p‖ ≤ 1 := by
  by_cases hp : p = 0
  · subst hp
    unfold io_estimate
    rw [if_pos rfl]
    simp
  · unfold io_estimate
    rw [if_neg hp]
    rw [norm_smul]
    have h_nonneg : ∀ i ∈ Finset.univ, 0 ≤ |p i| := fun _ _ => abs_nonneg _
    have h_sq := Finset.sum_sq_le_sq_sum_of_nonneg h_nonneg
    have h_sum_nonneg : 0 ≤ ∑ i : Fin d, |p i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    have h_sqrt := Real.sqrt_le_sqrt h_sq
    rw [Real.sqrt_sq h_sum_nonneg] at h_sqrt
    have hp_le_sum : ‖p‖ ≤ ∑ i : Fin d, |p i| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs]
      exact h_sqrt
    set M := max 1 (∑ i : Fin d, |p i|)
    have h1M : 1 ≤ M := le_max_left 1 _
    have h0M : 0 < M := by linarith
    have h_p_le_M : ‖p‖ ≤ M := le_trans hp_le_sum (le_max_right 1 _)
    have h_norm_inv : ‖M⁻¹‖ = M⁻¹ := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h0M)]
    rw [h_norm_inv]
    have h_mul : M⁻¹ * ‖p‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left h_p_le_M (le_of_lt (inv_pos.mpr h0M))
    rw [inv_mul_cancel₀ (ne_of_gt h0M)] at h_mul
    exact h_mul
