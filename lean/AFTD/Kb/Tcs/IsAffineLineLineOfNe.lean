import AFTD.Prelude
import AFTD.Kb.Tcs.IsAffineLine

/-!
# is_affine_line_line_of_ne

Topic: combinatorics   Node: 928e85c86cb7

Provenance: helper lemma. folklore

For any two distinct points in the Euclidean plane ℝ², their affine span forms an affine line.
-/

/-- The affine span of two distinct points in the Euclidean plane is an affine line. -/
theorem is_affine_line_line_of_ne {p1 p2 : EuclideanSpace ℝ (Fin 2)} (h : p1 ≠ p2) :
    is_affine_line (line[ℝ, p1, p2]) := by
  dsimp [is_affine_line]
  rw [direction_affineSpan]
  rw [vectorSpan_pair]
  apply finrank_span_singleton
  rwa [vsub_ne_zero]
