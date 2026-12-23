import AFTD.Prelude

/-!
# simple_graph_is_locally_irregular

Topic: graphs   Node: 843a002a260e

Provenance: formalization of a published result. Source: arXiv:2612.33060 Section 1

A finite simple graph G is locally irregular if the ends of every edge have different degrees, meaning that for all adjacent vertices u and v, the degree of u differs from the degree of v.
-/

/-- A finite simple graph is locally irregular if adjacent vertices have distinct degrees. -/
def simple_graph_is_locally_irregular {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  open scoped Classical in
  ∀ ⦃u v : V⦄, G.Adj u v → G.degree u ≠ G.degree v
