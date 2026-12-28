import AFTD.Prelude

/-!
# CoordinateLine

Topic: graphs   Node: 2eb6d51673d5

Provenance: formalization of a published result. Source: arXiv:2612.38329 Section 1

Given a dimension d : ℕ and a type α, CoordinateLine d α is the subtype of subsets L ⊆ (Fin d → α) such that there exist an index i : Fin d and a point x : Fin d → α satisfying L = {y : Fin d → α | ∀ j : Fin d, j ≠ i → y j = x j}.
-/

/-- A coordinate line in α^d is the subtype of subsets agreeing on all coordinates except possibly one. -/
def CoordinateLine (d : ℕ) (α : Type*) : Type _ := {L : Set (Fin d → α) // ∃ (i : Fin d) (x : Fin d → α), L = {y | ∀ j ≠ i, y j = x j}}
