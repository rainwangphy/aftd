import AFTD.Prelude

/-!
# ball_intersection_weight

Topic: information   Node: 3b7545f7c8ee

Provenance: formalization of a published result. Source: arXiv:2612.49172 Sec. 2.2

For natural numbers q and n, the function ball_intersection_weight takes two words x and y in (Fin n → Fin q) and returns the natural number defined to be 0 if x = y, q / 2 (by natural number division) if hammingDist x y = 1, 1 if hammingDist x y = 2, and 0 otherwise.
-/

/-- Edge multiplicity in the ball-intersection multigraph of the Hamming space H(n, q). -/
def ball_intersection_weight (q n : ℕ) (x y : Fin n → Fin q) : ℕ :=
  if x = y then 0
  else if hammingDist x y = 1 then q / 2
  else if hammingDist x y = 2 then 1
  else 0
