import AFTD.Prelude

/-!
# simple_graph_is_proper_edge_coloring

Topic: graphs   Node: 7078a6b617f8

Provenance: formalization of a published result. Source: folklore

A function c on the edge set of a simple graph G is a proper edge-coloring with colors in {1, ..., k} if each edge receives a color between 1 and k and adjacent edges in the line graph receive distinct colors.
-/

/-- A proper edge-coloring of a simple graph G using colors in {1, ..., k}. -/
def simple_graph_is_proper_edge_coloring {V : Type*} (G : SimpleGraph V) (k : ℕ) (c : G.edgeSet → ℕ) : Prop := (∀ e, 1 ≤ c e ∧ c e ≤ k) ∧ ∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂
