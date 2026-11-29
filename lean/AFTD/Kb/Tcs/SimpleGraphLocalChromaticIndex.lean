import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsProperEdgeColoring
import AFTD.Kb.Tcs.SimpleGraphIsLocallyBounded

/-!
# simple_graph_local_chromatic_index

Topic: graphs   Node: 43d7429a9cc0

Provenance: formalization of a published result. Source: arXiv:2611.29111, Section 1

For a finite simple graph G with decidable adjacency on a finite vertex type V with decidable equality, the local chromatic index chi'_loc(G) is the infimum of all k such that G admits a proper edge-coloring c : G.edgeSet → ℕ with colors in {1, ..., k} that is locally bounded.
-/

/-- The local chromatic index chi'_loc(G) of a simple graph G. -/
noncomputable def simple_graph_local_chromatic_index {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := sInf {k : ℕ | ∃ c : G.edgeSet → ℕ, simple_graph_is_proper_edge_coloring G k c ∧ simple_graph_is_locally_bounded G c}
