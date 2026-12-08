import AFTD.Prelude
import AFTD.Kb.Tcs.IsGridRectangle

/-!
# is_valid_blackout

Topic: combinatorics   Node: 42be43561c55

Provenance: formalization of a published result. Source: arXiv:2612.06440, Definition 3

A blackout S ⊆ Fin m × Fin h is valid if whenever two grid rectangles R₁ and R₂ have the same presentation R₁ \ S = R₂ \ S, then R₁ = R₂.
-/

/-- A blackout S is valid if distinct grid rectangles have distinct sets of corners outside S. -/
def is_valid_blackout (m h : ℕ) (S : Finset (Fin m × Fin h)) : Prop := ∀ R₁ R₂ : Finset (Fin m × Fin h), is_grid_rectangle m h R₁ → is_grid_rectangle m h R₂ →
    R₁ \ S = R₂ \ S → R₁ = R₂
