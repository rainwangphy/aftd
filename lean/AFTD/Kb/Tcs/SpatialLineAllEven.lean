import AFTD.Prelude
import AFTD.Kb.Tcs.SpatialOccupiedLines

/-!
# spatial_line_all_even

Topic: combinatorics   Node: bb9808ff24b3

Provenance: formalization of a published result. Source: arXiv:2612.11566, Section 1

A finite set S in ℝ³ is line-all-even if S is nonempty and for every one-dimensional subspace ℓ of ℝ³, the number of affine lines parallel to ℓ meeting S is even.
-/

open Module in
/-- A finite set in ℝ³ is line-all-even if it is nonempty and meets an even number of parallel lines in every direction. -/
def spatial_line_all_even (S : Finset (EuclideanSpace ℝ (Fin 3))) : Prop := S.Nonempty ∧ ∀ ℓ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)), finrank ℝ ℓ = 1 → Even (spatial_occupied_lines S ℓ)
