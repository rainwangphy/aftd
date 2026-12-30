import AFTD.Prelude

/-!
# has_even_bridge

Topic: graphs   Node: 4b1185913563

Provenance: formalization of a published result. Source: arXiv:2612.42630 Section 2

A simple graph G on a finite vertex set V has an even bridge if there exists an edge e in the edge set of G that is a bridge in G, such that every connected component of G with e deleted has even cardinality.
-/

/-- A simple graph on a finite vertex set has an even bridge if it contains a bridge whose deletion leaves only connected components of even order. -/
def has_even_bridge {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop := ∃ e ∈ G.edgeSet, G.IsBridge e ∧ ∀ c : (G.deleteEdges {e}).ConnectedComponent, Even c.supp.ncard
