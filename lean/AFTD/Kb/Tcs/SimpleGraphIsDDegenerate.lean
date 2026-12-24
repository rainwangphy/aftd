import AFTD.Prelude

/-!
# simple_graph_is_d_degenerate

Topic: graphs   Node: 19f44f880763

Provenance: formalization of a published result. Source: arXiv:2612.35798, Section 1

A finite simple graph G is d-degenerate if every nonempty subset of vertices has a vertex with at most d neighbors in that subset.
-/

/-- A finite simple graph is d-degenerate if every nonempty subset of vertices induces a subgraph with a vertex of degree at most d. -/
def simple_graph_is_d_degenerate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop := ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (G.neighborFinset v ∩ S).card ≤ d
