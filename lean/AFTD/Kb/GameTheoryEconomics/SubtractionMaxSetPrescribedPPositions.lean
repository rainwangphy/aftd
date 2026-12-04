import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.SubtractionDiffDisjointIff
import AFTD.Kb.GameTheoryEconomics.SubtractionSubsetComplDiffOfDisjoint
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.Tcs.Order

/-!
# subtraction_max_set_prescribed_p_positions

Topic: combinatorial_games   Node: cc94beadb61b

Provenance: formalization of a published result. Source: arXiv:2612.03786, Theorem 1.1

Let W be a subset of Fin n → ℕ. If there exists a subtraction set S ⊆ (Fin n → ℕ) \ {0} whose P-position set is W, then M = (subtraction_diff W W)ᶜ does not contain 0, satisfies P_positions M = W, and every subtraction set S ⊆ (Fin n → ℕ) \ {0} with P_positions S = W satisfies S ⊆ M.
-/

open scoped Pointwise in
/-- Theorem 1.1 of arXiv:2612.03786: If S(W) is non-empty, M = (W - W)ᶜ is the maximum element in S(W). -/
theorem subtraction_max_set_prescribed_p_positions {n : ℕ}
    (W : Set (Fin n → ℕ))
    (hW : ∃ S : Set (Fin n → ℕ), (∀ s ∈ S, s ≠ 0) ∧ P_positions S = W) :
    let M : Set (Fin n → ℕ) := (subtraction_diff W W)ᶜ
    (∀ s ∈ M, s ≠ 0) ∧
    P_positions M = W ∧
    ∀ S : Set (Fin n → ℕ), (∀ s ∈ S, s ≠ 0) → P_positions S = W → S ⊆ M := by
  obtain ⟨S, hS, hPS⟩ := hW
  let M : Set (Fin n → ℕ) := (subtraction_diff W W)ᶜ
  have h0W : (0 : Fin n → ℕ) ∈ W := hPS ▸ zero_mem_P_positions S
  have hcompl : Wᶜ = W + S := (subtraction_P_positions_eq_iff_compl S hS W).mp hPS
  have hdisj : Disjoint (W + S) W := by
    rw [← hcompl]
    exact disjoint_compl_left
  have hSM : S ⊆ M := subtraction_subset_compl_diff_of_disjoint W S hdisj
  have hMne : ∀ s ∈ M, s ≠ 0 := by
    intro s hs hs0
    exact hs ⟨0, h0W, 0, h0W, by rw [hs0]; simp⟩
  have hWM : Wᶜ = W + M := by
    refine Set.Subset.antisymm ?_ ?_
    · intro a ha
      have ha' : a ∈ W + S := hcompl ▸ ha
      obtain ⟨w, hw, s, hs, hEq⟩ := Set.mem_add.mp ha'
      exact Set.mem_add.mpr ⟨w, hw, s, hSM hs, hEq⟩
    · intro a ha
      obtain ⟨w, hw, m, hm, hEq⟩ := Set.mem_add.mp ha
      rw [Set.mem_compl_iff]
      intro haW
      exact hm ⟨a, haW, w, hw, by rw [← hEq, add_comm]⟩
  refine ⟨hMne, ?_, ?_⟩
  · exact (subtraction_P_positions_eq_iff_compl M hMne W).mpr hWM
  · intro S' hS' hPS'
    have hcompl' : Wᶜ = W + S' := (subtraction_P_positions_eq_iff_compl S' hS' W).mp hPS'
    exact subtraction_subset_compl_diff_of_disjoint W S' (by
      rw [← hcompl']
      exact disjoint_compl_left)
