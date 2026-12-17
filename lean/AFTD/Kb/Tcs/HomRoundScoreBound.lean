import AFTD.Prelude
import AFTD.Kb.Tcs.IoEstimate

/-!
# hom_round_score_bound

Topic: online_algorithms   Node: bed5a3b8b4da

Provenance: helper lemma. arXiv:2612.23967 Lemma 1

In a single round of homogeneous play with query p and reply v satisfying ‖v‖ ≤ 1, ⟨io_estimate(p), v⟩ ≤ 0, and ⟨w, v⟩ ≥ 0, the strong score r = ⟨w - p, v⟩ is nonnegative and the homogeneous round loss ⟨w, v⟩ is at most r.
-/

/-- Single-round strong game legality and regret bound for homogeneous play (arXiv:2612.23967, Lemma 1). -/
theorem hom_round_score_bound {d : ℕ} (hd : 1 ≤ d)
    (w : EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d))
    (hv_norm : ‖v‖ ≤ 1)
    (hv_sep : @inner ℝ _ _ (io_estimate hd p) v ≤ 0)
    (hw_v : 0 ≤ @inner ℝ _ _ w v) :
    let r := @inner ℝ _ _ (w - p) v
    ‖v‖ ≤ 1 ∧ 0 ≤ r ∧ @inner ℝ _ _ w v ≤ r := by
  intro r
  have hp_v : @inner ℝ _ _ p v ≤ 0 := by
    by_cases hp : p = 0
    · rw [hp, inner_zero_left]
    · have hest : io_estimate hd p = (max 1 (∑ i : Fin d, |p i|))⁻¹ • p := by
        unfold io_estimate
        rw [if_neg hp]
      have h := hv_sep
      rw [hest] at h
      rw [real_inner_smul_left] at h
      set M := max 1 (∑ i : Fin d, |p i|)
      have h1M : 1 ≤ M := le_max_left 1 _
      have h0M : 0 < M := lt_of_lt_of_le zero_lt_one h1M
      have h0Minv : 0 < M⁻¹ := inv_pos.mpr h0M
      nlinarith
  have hr_eq : r = @inner ℝ _ _ w v - @inner ℝ _ _ p v := by
    dsimp [r]
    exact inner_sub_left _ _ _
  have hr_nonneg : 0 ≤ r := by
    linarith
  have h_le_r : @inner ℝ _ _ w v ≤ r := by
    linarith
  exact ⟨hv_norm, hr_nonneg, h_le_r⟩
