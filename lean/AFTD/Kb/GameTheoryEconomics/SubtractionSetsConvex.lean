import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl

/-!
# subtraction_sets_convex

Topic: combinatorial_games   Node: a2e2140e908f

Provenance: formalization of a published result. Source: arXiv:2612.03786 Theorem 1.4

Let n be a natural number and let W ⊆ Fin n → ℕ. Let S₁, S₂, S ⊆ (Fin n → ℕ) \ {0}. If P_positions S₁ = W, P_positions S₂ = W, and S₁ ⊆ S ⊆ S₂, then P_positions S = W.
-/

open scoped Pointwise in
/-- Theorem 1.4 (PR-2206): Convexity of the family of subtraction sets sharing the same P-positions. -/
theorem subtraction_sets_convex (n : ℕ) (W : Set (Fin n → ℕ)) (S₁ S₂ S : Set (Fin n → ℕ))
    (hS₁ : ∀ s ∈ S₁, s ≠ 0) (hS₂ : ∀ s ∈ S₂, s ≠ 0) (hS : ∀ s ∈ S, s ≠ 0)
    (h1 : P_positions S₁ = W) (h2 : P_positions S₂ = W)
    (hs1 : S₁ ⊆ S) (hs2 : S ⊆ S₂) :
    P_positions S = W := by
  rw [subtraction_P_positions_eq_iff_compl S hS W]
  have h1' : Wᶜ = W + S₁ := (subtraction_P_positions_eq_iff_compl S₁ hS₁ W).mp h1
  have h2' : Wᶜ = W + S₂ := (subtraction_P_positions_eq_iff_compl S₂ hS₂ W).mp h2
  have hsub1 : Wᶜ ⊆ W + S := by
    rw [h1']
    exact Set.add_subset_add_left hs1
  have hsub2 : W + S ⊆ Wᶜ := by
    rw [h2']
    exact Set.add_subset_add_left hs2
  exact le_antisymm hsub1 hsub2
