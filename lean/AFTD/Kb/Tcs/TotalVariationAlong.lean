import AFTD.Prelude

/-!
# total_variation_along

Topic: graphs   Node: 52bb8f70bb57

Provenance: formalization of a published result. Source: arXiv:2611.36548 Lemma 5

The total variation of an integer-valued function d : α → ℤ along a list of elements Q : List α over an arbitrary type α is the integer sum of |d v - d u| over all consecutive pairs (u, v) in Q given by Q.zip Q.tail.
-/

/-- Total variation of an integer-valued function d along consecutive pairs of a list Q. -/
def total_variation_along {α : Type*} (d : α → ℤ) (Q : List α) : ℤ := ((Q.zip Q.tail).map (fun uv => |d uv.2 - d uv.1|)).sum
