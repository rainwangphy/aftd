import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsOneModKEdgeColoring

/-!
# simple_graph_modular_chromatic_index

Topic: graphs   Node: 4bb3145fe131

Provenance: formalization of a published result. Source: arXiv:2612.35798, Section 1

The modular chromatic index of a finite simple graph G with respect to k is the minimum number of colors m such that G admits a 1 mod k edge-coloring with m colors.
-/

/-- The modular chromatic index chi'_k(G) is the minimum number of colors in a 1 mod k edge-coloring of G. -/
noncomputable def simple_graph_modular_chromatic_index {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ := sInf {m : ℕ | ∃ c : G.edgeSet → Fin m, simple_graph_is_one_mod_k_edge_coloring G k m c}
