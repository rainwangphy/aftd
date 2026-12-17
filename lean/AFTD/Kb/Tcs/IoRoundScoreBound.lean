import AFTD.Prelude
import AFTD.Kb.Tcs.IoEstimate
import AFTD.Kb.Tcs.IoHalfDiffNormLeOne

/-!
# io_round_score_bound

Topic: online_algorithms   Node: 99062fa90ff3

Provenance: helper lemma. arXiv:2612.23967 Lemma 1

In a single round of online inverse linear optimization with query p, menu X contained in the Euclidean unit ball, learner choice x_hat maximizing ⟨io_estimate(p), ·⟩ over X, and expert choice x_star maximizing ⟨w, ·⟩ over X, the reply g = (x_star - x_hat)/2 satisfies ‖g‖ ≤ 1, the strong score r = ⟨w - p, g⟩ is nonnegative, and the round loss ⟨w, x_star - x_hat⟩ is at most 2 * r.
-/

/-- Single-round strong game legality and regret bound for online inverse optimization (arXiv:2612.23967, Lemma 1). -/
theorem io_round_score_bound {d : ℕ} (hd : 1 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (x_star x_hat : EuclideanSpace ℝ (Fin d))
    (hx_star_in : x_star ∈ X) (hx_hat_in : x_hat ∈ X)
    (hX_bound : ∀ x ∈ X, ‖x‖ ≤ 1)
    (hx_hat_max : ∀ x ∈ X, @inner ℝ _ _ (io_estimate hd p) x ≤ @inner ℝ _ _ (io_estimate hd p) x_hat)
    (hx_star_max : ∀ x ∈ X, @inner ℝ _ _ w x ≤ @inner ℝ _ _ w x_star) :
    let g := (1 / 2 : ℝ) • (x_star - x_hat)
    let r := @inner ℝ _ _ (w - p) g
    ‖g‖ ≤ 1 ∧ 0 ≤ r ∧ @inner ℝ _ _ w (x_star - x_hat) ≤ 2 * r := by
  intro g r
  have hg_norm : ‖g‖ ≤ 1 := by
    exact io_half_diff_norm_le_one (hX_bound _ hx_star_in) (hX_bound _ hx_hat_in)
  have hp_diff : @inner ℝ _ _ p (x_star - x_hat) ≤ 0 := by
    by_cases hp : p = 0
    · rw [hp, inner_zero_left]
    · have hest : io_estimate hd p = (max 1 (∑ i : Fin d, |p i|))⁻¹ • p := by
        unfold io_estimate
        rw [if_neg hp]
      have h := hx_hat_max x_star hx_star_in
      rw [hest] at h
      rw [real_inner_smul_left, real_inner_smul_left] at h
      set M := max 1 (∑ i : Fin d, |p i|)
      have h1M : 1 ≤ M := le_max_left 1 _
      have h0M : 0 < M := lt_of_lt_of_le zero_lt_one h1M
      have h0Minv : 0 < M⁻¹ := inv_pos.mpr h0M
      have h_le : @inner ℝ _ _ p x_star ≤ @inner ℝ _ _ p x_hat :=
        (mul_le_mul_iff_of_pos_left h0Minv).mp h
      rw [inner_sub_right]
      linarith
  have hw_diff : 0 ≤ @inner ℝ _ _ w (x_star - x_hat) := by
    have h := hx_star_max x_hat hx_hat_in
    rw [inner_sub_right]
    linarith
  have hg_p : @inner ℝ _ _ p g ≤ 0 := by
    dsimp [g]
    rw [real_inner_smul_right]
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    nlinarith
  have hg_w : 0 ≤ @inner ℝ _ _ w g := by
    dsimp [g]
    rw [real_inner_smul_right]
    have : (0 : ℝ) ≤ 1 / 2 := by norm_num
    nlinarith
  have hr_eq : r = @inner ℝ _ _ w g - @inner ℝ _ _ p g := by
    dsimp [r]
    exact inner_sub_left _ _ _
  have hr_nonneg : 0 ≤ r := by
    linarith
  have h_loss_le : @inner ℝ _ _ w (x_star - x_hat) ≤ 2 * r := by
    have h2wg : 2 * @inner ℝ _ _ w g = @inner ℝ _ _ w (x_star - x_hat) := by
      dsimp [g]
      rw [real_inner_smul_right]
      ring
    linarith
  exact ⟨hg_norm, hr_nonneg, h_loss_le⟩
