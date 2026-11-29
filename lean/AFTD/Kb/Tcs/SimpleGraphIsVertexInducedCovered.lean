import AFTD.Prelude

/-!
# simple_graph_is_vertex_induced_covered

Topic: graphs   Node: 0c649e1b2b48

Provenance: formalization of a published result. Source: arXiv:2611.32711, Definition 3.1

A simple graph G is vertex induced H-covered if for every vertex v in V(G), there exists a finite subset of vertices s' containing v such that the induced subgraph G[s'] is isomorphic to H.
-/

/-- A simple graph G is vertex induced H-covered if every vertex is contained in an induced subgraph isomorphic to H. -/
def simple_graph_is_vertex_induced_covered {V : Type*} {W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) : Prop := ∀ v : V, ∃ s' : Finset V, v ∈ s' ∧ Nonempty (G.induce (s' : Set V) ≃g H)
