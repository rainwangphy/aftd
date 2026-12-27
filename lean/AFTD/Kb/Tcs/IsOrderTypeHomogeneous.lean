import AFTD.Prelude

/-!
# is_order_type_homogeneous

Topic: combinatorics   Node: a179f5393c65

Provenance: formalization of a published result. Source: scout/2612-40327-alternating-tverberg-partitions-with-tolerance.md:99

An ordered set of n points p in ℝ^d is order-type homogeneous if all (d+1)-tuples of points in increasing index order have strictly positive orientation determinant, or all have strictly negative orientation determinant.
-/

/-- An ordered sequence of points in ℝ^d is order-type homogeneous if all (d+1)-tuples have the same orientation determinant sign. -/
def is_order_type_homogeneous (d n : ℕ) (p : Fin n → (Fin d → ℝ)) : Prop :=
  (∀ f : Fin (d + 1) ↪o Fin n, (0 : ℝ) < Matrix.det (fun i j ↦ Matrix.vecCons (1 : ℝ) (p (f j)) i)) ∨
  (∀ f : Fin (d + 1) ↪o Fin n, Matrix.det (fun i j ↦ Matrix.vecCons (1 : ℝ) (p (f j)) i) < (0 : ℝ))
