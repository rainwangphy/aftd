import AFTD.Prelude
import AFTD.Kb.Tcs.CompleteGraphCrossings

/-!
# complete_graph_crossing_number

Topic: graphs   Node: 7f9987115759

Provenance: formalization of a published result. Source: arXiv:2612.44632

For natural numbers k and n, the k-page crossing number complete_graph_crossing_number k n of the complete graph K_n is the infimum of the set of crossing counts complete_graph_crossings n k f over all edge-to-page assignments f : Fin n → Fin n → Fin k.
-/

/-- The k-page crossing number ν_k(K_n) of the complete graph K_n. -/
noncomputable def complete_graph_crossing_number (k n : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ f : Fin n → Fin n → Fin k, complete_graph_crossings n k f = m }
