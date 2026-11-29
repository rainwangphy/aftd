import AFTD.Prelude

/-!
# simple_graph_is_anchor_free

Topic: graphs   Node: ee889bdf5f0c

Provenance: formalization of a published result. Source: arXiv:2611.32711, Definition 2.2

A finite simple graph G is anchor-free if for every vertex subset s with 0 < s.card and s.card < |V(G)|, the number of vertex subsets s' inducing a subgraph isomorphic to G[s] is not equal to 1.
-/

open scoped Classical in
/-- A finite simple graph is anchor-free if every non-empty proper induced subgraph occurs with count not equal to 1. -/
def simple_graph_is_anchor_free {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∀ s : Finset V, 0 < s.card → s.card < Fintype.card V →
    Finset.card (Finset.filter (fun s' : Finset V => Nonempty (G.induce (s' : Set V) ≃g G.induce (s : Set V))) Finset.univ) ≠ 1
