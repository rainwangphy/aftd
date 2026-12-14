import AFTD.Prelude
import AFTD.Kb.Tcs.IsCycleGraph

/-!
# cycleGraph_is_cycle_graph

Topic: graphs   Node: a6c7e7d06176

Provenance: helper lemma. Mathlib.Combinatorics.SimpleGraph.CycleGraph

For any natural number n, the standard cycle graph cycleGraph n on Fin n is a cycle graph.
-/

/-- The standard cycle graph on Fin n is a cycle graph. -/
theorem cycleGraph_is_cycle_graph (n : ℕ) : is_cycle_graph (SimpleGraph.cycleGraph n) := by
  unfold is_cycle_graph
  rw [Fintype.card_fin]
  exact ⟨SimpleGraph.Iso.refl⟩
