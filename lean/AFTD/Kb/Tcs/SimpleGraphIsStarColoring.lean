import AFTD.Prelude

/-!
# simple_graph_is_star_coloring

Topic: graphs   Node: 330ef334c254

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

A star coloring of a simple graph G is a vertex coloring function c : V → C such that c is proper (adjacent vertices receive distinct colors) and no 4-vertex path is 2-colored: for every walk p that is a path of length 3, its vertices do not all receive colors from a set of at most two colors.
-/

/-- A star coloring is a proper coloring with no bichromatic path of length 3. -/
def simple_graph_is_star_coloring {V C : Type*} (G : SimpleGraph V) (c : V → C) : Prop := (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsPath → p.length = 3 → ¬ ∃ c₁ c₂, ∀ w ∈ p.support, c w = c₁ ∨ c w = c₂
