import AFTD.Prelude
import AFTD.Kb.Tcs.IsIntervalGraph

/-!
# is_interval_graph_top

Topic: online_algorithms   Node: eee0a313d1bc

Provenance: helper lemma. folklore

For every natural number n, the complete graph on Fin n is an interval graph.
-/

/-- The complete graph on Fin n is an interval graph. -/
theorem is_interval_graph_top (n : ℕ) :
    is_interval_graph (⊤ : SimpleGraph (Fin n)) := by
  unfold is_interval_graph
  refine ⟨fun _ => {(0 : ℝ)}, ?_, ?_⟩
  · intro v
    exact ⟨Set.singleton_nonempty 0, Set.ordConnected_singleton⟩
  · intro u v
    simp [SimpleGraph.top_adj]
