import AFTD.Prelude

/-!
# two_connected_vertex_set

Topic: graphs   Node: de8b72376c68

Provenance: helper lemma. step towards two_connected_subgraph_small_order_of_min_degree

A vertex set S of a graph G is 2-connected if G[S] is connected and G[S \ {v}] is connected for every v in S. (Sanity: singletons fail, since S \ {v} is empty; a 4-cycle satisfies it, see two_connected_four_cycle.)
-/

/-- Vertex set S induces a 2-connected subgraph: G[S] connected and G[S \ {v}] connected for every v in S. -/
def two_connected_vertex_set {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V) : Prop := (G.induce (↑S : Set V)).Connected ∧ ∀ v ∈ S, (G.induce (↑(S.erase v) : Set V)).Connected
