import AFTD.Prelude

/-!
# circular_arc_lengths

Topic: elementary_number_theory   Node: a27dd5e4a84e

Provenance: formalization of a published result. Source: arXiv:2611.40197 Def. 3.1

Given a natural number p and a list of natural numbers L, returns the empty list if L is empty, and if L has head x and tail xs, returns the pairwise natural number differences between xs ++ [x + p] and x :: xs, representing the circular arc lengths along a circle of perimeter p.
-/

/-- The circular arc lengths between consecutive elements in a sorted list of natural numbers on a circle of perimeter p. -/
def circular_arc_lengths (p : ℕ) : List ℕ → List ℕ
| [] => []
| x :: xs => List.zipWith (· - ·) (xs ++ [x + p]) (x :: xs)
