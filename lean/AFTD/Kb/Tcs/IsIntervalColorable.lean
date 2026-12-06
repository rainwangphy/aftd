import AFTD.Prelude

/-!
# is_interval_colorable

Topic: graphs   Node: 6997502543c6

Provenance: formalization of a published result. Source: arXiv:2612.05310, Section 1

A simple graph admits an interval w-coloring if there is a proper edge-coloring whose colors range over {1, ..., w} and such that the set of colors on edges incident to every nonisolated vertex forms a contiguous integer interval.
-/

/-- A simple graph admits an interval w-coloring if there is a proper edge-coloring with range 1..w whose incident colors at every nonisolated vertex form a contiguous integer interval. -/
def is_interval_colorable {V : Type*} (G : SimpleGraph V) (w : ℕ) : Prop := ∃ c : G.edgeSet → ℕ,
  (∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂) ∧
  Set.range c = Set.Icc 1 w ∧
  ∀ v : V, (G.neighborSet v).Nonempty → ∃ a b : ℕ, { c ⟨s(v, u), h⟩ | (u : V) (h : G.Adj v u) } = Set.Icc a b
