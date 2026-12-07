import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphHasGoodEdgeLabelling

/-!
# max_good_edge_labelling_edges

Topic: combinatorics   Node: c6639b76737c

Provenance: formalization of a published result. Source: arXiv:2612.04841, Section 1, paragraph after Theorem B

The maximum number of edges f(n) of a simple graph on Fin n that admits a good edge labelling.
-/

/-- The maximum number of edges of a simple graph on Fin n admitting a good edge labelling. -/
noncomputable def max_good_edge_labelling_edges (n : ℕ) : ℕ := open scoped Classical in
  sSup { m : ℕ | ∃ (G : SimpleGraph (Fin n)),
    simple_graph_has_good_edge_labelling G ∧ G.edgeFinset.card = m }
