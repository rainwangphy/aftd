import AFTD.Prelude

/-!
# is_neighbor_locating_coloring

Topic: graphs   Node: 6739d918e7bc

Provenance: formalization of a published result. Source: arXiv:2612.25442:101

A proper vertex coloring C of a simple graph G is neighbor-locating if for every pair of distinct vertices u and v sharing the same color C u = C v, the set of colors of the neighbors of u is distinct from the set of colors of the neighbors of v.
-/

/-- A coloring is neighbor-locating if distinct vertices with the same color have distinct neighbor color sets. -/
def is_neighbor_locating_coloring {V α : Type*} (G : SimpleGraph V) (C : G.Coloring α) : Prop := ∀ ⦃u v : V⦄, C u = C v → C '' G.neighborSet u = C '' G.neighborSet v → u = v
