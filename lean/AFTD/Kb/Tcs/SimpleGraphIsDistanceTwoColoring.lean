import AFTD.Prelude

/-!
# simple_graph_is_distance_two_coloring

Topic: graphs   Node: e2a9b45441ae

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

A vertex coloring of a simple graph is a 2-distance coloring if any two distinct vertices at distance at most 2 receive different colors.
-/

/-- A 2-distance coloring assigns distinct colors to any two vertices at distance at most 2. -/
def simple_graph_is_distance_two_coloring {V C : Type*} (G : SimpleGraph V) (c : V → C) : Prop := ∀ ⦃u v : V⦄, u ≠ v → G.edist u v ≤ 2 → c u ≠ c v
