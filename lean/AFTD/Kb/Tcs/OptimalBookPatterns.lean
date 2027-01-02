import AFTD.Prelude
import AFTD.Kb.Tcs.BookDiagonalPattern
import AFTD.Kb.Tcs.CompleteGraphBookCrossings
import AFTD.Kb.Tcs.BookCrossingBound

/-!
# optimal_book_patterns

Topic: graphs   Node: 06f95ec7399c

Provenance: formalization of a published result. Source: OP-4689, arXiv:2612.44632, Sections 7 and 9, Question 1. Theorems 20(b), 24 and 25. The target is the displayed crossing count, and patterns keep the vertices fixed.

For natural n and k, optimal_book_patterns n k is the image under book_diagonal_pattern of the set of all functions D from Sym2 (Fin n) to Fin k with complete_graph_book_crossings D = book_crossing_bound n k.
-/

def optimal_book_patterns (n k : ℕ) : Set (Set (Sym2 (Fin n) × Sym2 (Fin n))) :=
  book_diagonal_pattern '' {D : Sym2 (Fin n) → Fin k |
    complete_graph_book_crossings D = book_crossing_bound n k}
