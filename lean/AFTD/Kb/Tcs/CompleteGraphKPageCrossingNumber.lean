import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteGraphBookCrossings

/-!
# complete_graph_k_page_crossing_number

Topic: graphs   Node: fbe11bbf9c11

Provenance: formalization of a published result. Source: arXiv:2612.44632 Section 1.1

The k-page crossing number ν_k(K_n) of the complete graph K_n is the minimum number of crossings over all k-page book drawings of K_n.
-/

/-- The k-page crossing number of the complete graph K_n. -/
noncomputable def complete_graph_k_page_crossing_number (n k : ℕ) : ℕ :=
  sInf (Set.range (fun D : Sym2 (Fin n) → Fin k => complete_graph_book_crossings D))
