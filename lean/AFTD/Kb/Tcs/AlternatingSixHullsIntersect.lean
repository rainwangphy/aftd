import AFTD.Prelude

/-!
# AlternatingSixHullsIntersect

Topic: combinatorics   Node: b787b7bf1413

Provenance: helper lemma. step towards op_4491_alternating_tverberg_five_six_eq_forty_one

The alternating partition of p : Fin n → ℝ⁵ into the six classes {j : j ≡ i mod 6} has intersecting convex hulls.
-/

/-- The six colour classes of the alternating 6-partition of p have a common point of their convex hulls. -/
def AlternatingSixHullsIntersect (n : ℕ) (p : Fin n → (Fin 5 → ℝ)) : Prop := (⋂ (i : Fin 6), convexHull ℝ (p '' { j : Fin n | j.val % 6 = i.val })).Nonempty
