import AFTD.Prelude

/-!
# DirectedMultigraphInstance

Topic: approximation   Node: 6c4030704e75

Provenance: formalization of a published result. Source: arXiv:2311.09941

An instance of the directed k-arc-connected multisubgraph problem consisting of an order n ≥ 2, a set of directed arcs forming a strongly connected digraph, and non-negative arc costs.
-/

/-- An instance of the directed k arc connected multisubgraph problem: a finite strongly connected digraph on at least two vertices with non-negative arc costs. -/
structure DirectedMultigraphInstance where
  n : ℕ
  hn : 2 ≤ n
  arcs : Finset (Fin n × Fin n)
  strongly_connected : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ a ∈ arcs, a.1 ∈ S ∧ a.2 ∉ S
  cost : (Fin n × Fin n) → ℝ
  cost_nonneg : ∀ a ∈ arcs, 0 ≤ cost a
