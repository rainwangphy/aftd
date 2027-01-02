import AFTD.Prelude

/-!
# book_diagonal_pattern

Topic: graphs   Node: eb9b33035c12

Provenance: formalization of a published result. Source: OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Theorem 20(b), fixed vertices. Encode page classes by their equality relation on diagonals, discarding sides and loops.

For natural n and k and D assigning a page in Fin k to each unordered pair of vertices in Fin n, define book_diagonal_pattern D as the set of ordered pairs (e,f) of unordered vertex pairs such that both e and f belong to the edge set of the complement of the cycle graph on Fin n and D e = D f. The two diagonals may be equal.
-/

def book_diagonal_pattern {n k : ℕ} (D : Sym2 (Fin n) → Fin k) :
    Set (Sym2 (Fin n) × Sym2 (Fin n)) :=
  {p | p.1 ∈ (SimpleGraph.cycleGraph n)ᶜ.edgeSet ∧
       p.2 ∈ (SimpleGraph.cycleGraph n)ᶜ.edgeSet ∧ D p.1 = D p.2}
