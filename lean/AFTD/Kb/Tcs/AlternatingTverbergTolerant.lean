import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_tolerant

Topic: combinatorics   Node: 8e3c84665de4

Provenance: formalization of a published result. Source: scout/2612-40327-alternating-tverberg-partitions-with-tolerance.md:110

A number n of points in ℝ^d guarantees that the alternating partition into r sets has tolerance at least t if for every order-type homogeneous sequence p of length n, and every subset Y of indices of size at most t, the convex hulls of the r sets of the alternating partition minus Y have nonempty intersection.
-/

/-- Predicate that n points in ℝ^d guarantee the alternating partition into r sets has tolerance at least t. -/
def alternating_tverberg_tolerant (d r t n : ℕ) : Prop :=
  ∀ (p : Fin n → (Fin d → ℝ)),
    is_order_type_homogeneous d n p →
    ∀ (Y : Finset (Fin n)), Y.card ≤ t →
      (⋂ (i : Fin r), convexHull ℝ (p '' { j : Fin n | j.val % r = i.val ∧ j ∉ Y })).Nonempty
