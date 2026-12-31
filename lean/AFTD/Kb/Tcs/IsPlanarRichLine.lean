import AFTD.Prelude

/-!
# is_planar_rich_line

Topic: combinatorics   Node: 6d8c1f9438b3

Provenance: formalization of a published result. Source: arXiv:2612.44130, Section 1.1, Definition 1.1

Given a finite set S of points in the plane ℝ × ℝ, a natural number n, and an affine subspace L of ℝ × ℝ over ℝ, is_planar_rich_line S n L asserts that L has direction of dimension 1 and contains at least n points of S (that is, the cardinality of the subset of points of S lying on L is at least n).
-/

/-- A line in the real plane ℝ × ℝ is n-rich with respect to a point set S if it has dimension 1 and contains at least n points of S. -/
def is_planar_rich_line (S : Finset (ℝ × ℝ)) (n : ℕ) (L : AffineSubspace ℝ (ℝ × ℝ)) : Prop := open scoped Classical in Module.finrank ℝ L.direction = 1 ∧ n ≤ (S.filter (· ∈ L)).card
