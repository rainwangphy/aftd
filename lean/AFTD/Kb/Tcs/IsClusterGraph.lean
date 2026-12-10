import AFTD.Prelude

/-!
# is_cluster_graph

Topic: graphs   Node: 0f348b1e69b1

Provenance: formalization of a published result. Source: arXiv:2612.12043 Section 1

A simple graph is a cluster graph if it is a disjoint union of cliques, i.e., every connected component is a clique.
-/

/-- A simple graph is a cluster graph if every connected component is a complete graph. -/
def is_cluster_graph {V : Type*} (G : SimpleGraph V) : Prop := ∀ c : G.ConnectedComponent, G.IsClique c.supp
