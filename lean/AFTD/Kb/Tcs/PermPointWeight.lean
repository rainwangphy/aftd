import AFTD.Prelude

/-!
# perm_point_weight

Topic: combinatorics   Node: 1def9eee1442

Provenance: formalization of a published result. Source: arXiv:1408.2559

The weight of coordinate i in {0, ..., n-1} is 1 if n is odd, and if n is even, point 0 has weight 2 and all other points have weight 1.
-/

/-- Point weight on {0, ..., n-1}: 1 for all points when n is odd; 2 for point 0 and 1 for others when n is even. -/
def perm_point_weight (n : ℕ) (i : Fin n) : ℕ := if n % 2 = 1 then 1 else if i.val = 0 then 2 else 1
