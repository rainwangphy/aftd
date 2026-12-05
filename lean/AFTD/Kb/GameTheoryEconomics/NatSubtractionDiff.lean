import AFTD.Prelude

/-!
# nat_subtraction_diff

Topic: combinatorial_games   Node: 6f6fb69bbeb9

Provenance: formalization of a published result. Source: arXiv:2612.03786

For subsets U and V of ℕ, nat_subtraction_diff U V is the set of differences x ∈ ℕ such that u = x + v for some u ∈ U and v ∈ V.
-/

/-- Nonnegative difference set of two subsets of ℕ. -/
def nat_subtraction_diff (U V : Set ℕ) : Set ℕ := {x | ∃ u ∈ U, ∃ v ∈ V, u = x + v}
