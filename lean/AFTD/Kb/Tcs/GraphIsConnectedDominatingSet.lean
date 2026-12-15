import AFTD.Prelude

/-!
# graph_is_connected_dominating_set

Topic: graphs   Node: 4c650fa460be

Provenance: formalization of a published result. Source: scout/2612-18670-vanishing-domination-ratios-in-graph-covers.md:104

A set of vertices D in a simple graph G is a connected dominating set if every vertex outside D has a neighbor in D and the induced subgraph G[D] is connected.
-/

/-- A set of vertices is a connected dominating set if it is dominating and its induced subgraph is connected. -/
def graph_is_connected_dominating_set {V : Type*} (G : SimpleGraph V) (D : Set V) : Prop := (∀ v ∉ D, ∃ u ∈ D, G.Adj v u) ∧ (G.induce D).Connected
