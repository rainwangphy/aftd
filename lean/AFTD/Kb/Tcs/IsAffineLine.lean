import AFTD.Prelude

/-!
# is_affine_line

Topic: combinatorics   Node: 4da709f63e5e

Provenance: formalization of a published result. Source: arXiv:2612.44130, Section 1

An affine line in the Euclidean plane ℝ² is an affine subspace whose direction has dimension 1 over ℝ.
-/

/-- An affine line in the real plane EuclideanSpace ℝ (Fin 2) is a 1-dimensional affine subspace. -/
def is_affine_line (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) : Prop := Module.finrank ℝ L.direction = 1
