import AFTD.Prelude

/-!
# simple_graph_is_acyclic_coloring

Topic: graphs   Node: 128734ea833e

Provenance: formalization of a published result. Source: arXiv:2612.31272 Sec. 1

An acyclic coloring of a simple graph is a proper vertex coloring in which no cycle is bichromatic.
-/

/-- An acyclic coloring is a proper coloring with no bichromatic cycles. -/
def simple_graph_is_acyclic_coloring {V C : Type*} (G : SimpleGraph V) (c : V → C) : Prop := (∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧
  ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → ¬ ∃ c₁ c₂, ∀ w ∈ p.support, c w = c₁ ∨ c w = c₂
