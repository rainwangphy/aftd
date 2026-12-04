import AFTD.Prelude

/-!
# subtraction_diff

Topic: combinatorial_games   Node: 2a18036853aa

Provenance: formalization of a published result. Source: arXiv:2612.03786, Section 1

For subsets U and V of Fin n → ℕ, the subtraction set subtraction_diff U V is the set of all x : Fin n → ℕ such that there exist u ∈ U and v ∈ V with u = x + v.
-/

/-- The subtraction set U - V of positions x such that u = x + v for some u ∈ U and v ∈ V. -/
def subtraction_diff {n : ℕ} (U V : Set (Fin n → ℕ)) : Set (Fin n → ℕ) := {x | ∃ u ∈ U, ∃ v ∈ V, u = x + v}
