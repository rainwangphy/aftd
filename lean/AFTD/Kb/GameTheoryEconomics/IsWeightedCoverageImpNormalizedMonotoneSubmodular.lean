import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeightedCoverage
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# is_weighted_coverage_imp_normalized_monotone_submodular

Topic: fair_division   Node: 8da670e809d2

Provenance: formalization of a published result. Source: arXiv:2612.14349 Sec. 2

Every weighted-coverage valuation on Finset (Fin m) is normalized (evaluates to 0 on the empty set), monotone with respect to inclusion, and submodular.
-/

/-- Weighted-coverage valuations are normalized, monotone, and submodular. -/
theorem is_weighted_coverage_imp_normalized_monotone_submodular {m : ℕ} (v : Finset (Fin m) → ℝ)
    (h : is_weighted_coverage v) : v ∅ = 0 ∧ Monotone v ∧ is_submodular v := by
  unfold is_weighted_coverage at h
  obtain ⟨k, F, w, hw, hv⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [hv ∅]
    simp
  · intro S T hST
    rw [hv S, hv T]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset_biUnion_of_subset_left F hST) (fun e _ _ => hw e)
  · intro S T j hST hjT
    have hAB : S.biUnion F ⊆ T.biUnion F := Finset.biUnion_subset_biUnion_of_subset_left F hST
    have hdiff : (F j ∪ T.biUnion F) \ T.biUnion F ⊆ (F j ∪ S.biUnion F) \ S.biUnion F := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨?_, ?_⟩
      · rcases Finset.mem_union.mp hx1 with h' | h'
        · exact Finset.mem_union_left _ h'
        · exact absurd h' hx2
      · intro hxA
        exact hx2 (hAB hxA)
    have hsum : ∑ e ∈ (F j ∪ T.biUnion F) \ T.biUnion F, w e
        ≤ ∑ e ∈ (F j ∪ S.biUnion F) \ S.biUnion F, w e :=
      Finset.sum_le_sum_of_subset_of_nonneg hdiff (fun e _ _ => hw e)
    have h1 : ∑ e ∈ (F j ∪ T.biUnion F) \ T.biUnion F, w e + ∑ e ∈ T.biUnion F, w e
        = ∑ e ∈ F j ∪ T.biUnion F, w e :=
      Finset.sum_sdiff (Finset.subset_union_right)
    have h2 : ∑ e ∈ (F j ∪ S.biUnion F) \ S.biUnion F, w e + ∑ e ∈ S.biUnion F, w e
        = ∑ e ∈ F j ∪ S.biUnion F, w e :=
      Finset.sum_sdiff (Finset.subset_union_right)
    rw [hv (insert j T), hv T, hv (insert j S), hv S, Finset.biUnion_insert,
      Finset.biUnion_insert]
    linarith
