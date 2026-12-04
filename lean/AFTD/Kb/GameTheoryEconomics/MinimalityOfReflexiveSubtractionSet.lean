import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsReflexiveSubtractionSet
import AFTD.Kb.GameTheoryEconomics.SubtractionDualCriterion
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositions
import AFTD.Kb.GameTheoryEconomics.ZeroNotMemSubtractionDual
import AFTD.Kb.GameTheoryEconomics.SubtractionDual

/-!
# minimality_of_reflexive_subtraction_set

Topic: combinatorial_games   Node: a24b8d301fd8

Provenance: formalization of a published result. Source: arXiv:2612.03458 Theorem 1.2

For any natural number n and reflexive subtraction set S : Set (Fin n → ℕ), every subset S₁ ⊆ S that has the same P-positions as S satisfies S₁ = S.
-/

open Pointwise in
private lemma minimality_of_reflexive_subtraction_set_aux {n : ℕ} {S : Set (Fin n → ℕ)}
    (hrefl : is_reflexive_subtraction_set S) :
    ∀ S₁ ⊆ S, (subtraction_p_positions S₁ : Set (Fin n → ℕ)) = subtraction_p_positions S → S₁ = S := by
  intro S₁ hS₁sub hP
  -- hrefl gives `subtraction_dual (subtraction_dual S) = S` definitionally.
  have hrefl' : subtraction_dual (subtraction_dual S) = S := hrefl
  -- 0 is not in S, since S is the dual of the dual.
  have hS_ne : (0 : Fin n → ℕ) ∉ S := by
    have h := zero_not_mem_subtraction_dual (subtraction_dual S)
    rw [hrefl'] at h
    exact h
  have hT_ne : (0 : Fin n → ℕ) ∉ subtraction_dual S := zero_not_mem_subtraction_dual S
  have hS₁_ne : (0 : Fin n → ℕ) ∉ S₁ := fun h => hS_ne (hS₁sub h)
  -- S₁ has the same dual as S.
  have hdual₁ : subtraction_dual S₁ = subtraction_dual S := by
    simp only [subtraction_dual]
    rw [hP]
  -- The partition criterion applied in the two relevant ways.
  have hS₁_part := (subtraction_dual_criterion hS₁_ne hT_ne).mp hdual₁.symm
  have hrefl_part := (subtraction_dual_criterion hT_ne hS_ne).mp hrefl'.symm
  -- Every element of S already lies in S₁.
  have hsub : S ⊆ S₁ := by
    intro s hs
    by_contra hs₁
    have hunion : s ∈ ({0} ∪ subtraction_dual S) ∪ (S₁ ∪ (subtraction_dual S + S₁)) := by
      rw [hS₁_part.1]
      exact Set.mem_univ s
    rcases hunion with h0D | hS1D
    · -- s ∈ {0} ∪ (subtraction_dual S)
      rcases h0D with hs0 | hsD
      · rw [Set.mem_singleton_iff] at hs0
        exact hS_ne (hs0 ▸ hs)
      · exact (Set.disjoint_left.mp hrefl_part.2) (Or.inr hs) (Or.inl hsD)
    · rcases hS1D with hsS1 | hsDS1
      · exact hs₁ hsS1
      · -- s ∈ (subtraction_dual S) + S₁  ⟹  s ∈ S + (subtraction_dual S)
        rw [Set.mem_add] at hsDS1
        obtain ⟨d, hd, s1, hs1, hsum⟩ := hsDS1
        have : s ∈ S + subtraction_dual S := by
          rw [Set.mem_add]
          exact ⟨s1, hS₁sub hs1, d, hd, by rw [add_comm]; exact hsum⟩
        exact (Set.disjoint_left.mp hrefl_part.2) (Or.inr hs) (Or.inr this)
  exact Set.Subset.antisymm hS₁sub hsub

/-- Minimality of reflexive subtraction sets on Fin n → ℕ among those with the same P-positions (Theorem 1.2 / PR-2195). -/
theorem minimality_of_reflexive_subtraction_set {n : ℕ} {S : Set (Fin n → ℕ)}
    (hrefl : is_reflexive_subtraction_set S) :
    ∀ S₁ ⊆ S, (subtraction_p_positions S₁ : Set (Fin n → ℕ)) = subtraction_p_positions S → S₁ = S := minimality_of_reflexive_subtraction_set_aux hrefl
