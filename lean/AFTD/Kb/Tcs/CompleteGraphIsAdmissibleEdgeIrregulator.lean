import AFTD.Prelude
import AFTD.Kb.Tcs.IsAdmissibleEdgeIrregulator
import AFTD.Kb.Tcs.SimpleWalkMeanHitCompleteGraph

/-!
# complete_graph_is_admissible_edge_irregulator

Topic: graphs   Node: 9212cfa00c12

Provenance: helper lemma. folklore

For every natural number n, the complete graph on n vertices is an admissible edge irregulator.
-/

/-- The complete graph on n vertices is an admissible edge irregulator. -/
theorem complete_graph_is_admissible_edge_irregulator (n : ℕ) :
    is_admissible_edge_irregulator (⊤ : SimpleGraph (Fin n)) := by first | exact simple_walk_mean_hit_complete_graph | (apply simple_walk_mean_hit_complete_graph <;> assumption) | (apply simple_walk_mean_hit_complete_graph <;> simp_all) | simpa using simple_walk_mean_hit_complete_graph | (simp only [is_admissible_edge_irregulator] at *; first | exact simple_walk_mean_hit_complete_graph | (apply simple_walk_mean_hit_complete_graph <;> assumption) | (apply simple_walk_mean_hit_complete_graph <;> simp_all) | simpa using simple_walk_mean_hit_complete_graph)
