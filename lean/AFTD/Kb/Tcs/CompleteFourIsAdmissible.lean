import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsAdmissible
import AFTD.Kb.Tcs.SimpleWalkMeanHitCompleteGraph

/-!
# complete_four_is_admissible

Topic: graphs   Node: b923d78630d9

Provenance: helper lemma. arXiv:2612.12817 Section 2

The complete graph K_4 on four vertices is an admissible graph (sanity check for admissibility).
-/

/-- The complete graph on four vertices is an admissible graph. -/
theorem complete_four_is_admissible : simple_graph_is_admissible (⊤ : SimpleGraph (Fin 4)) := by first | exact simple_walk_mean_hit_complete_graph | (apply simple_walk_mean_hit_complete_graph <;> assumption) | (apply simple_walk_mean_hit_complete_graph <;> simp_all) | simpa using simple_walk_mean_hit_complete_graph | (simp only [simple_graph_is_admissible] at *; first | exact simple_walk_mean_hit_complete_graph | (apply simple_walk_mean_hit_complete_graph <;> assumption) | (apply simple_walk_mean_hit_complete_graph <;> simp_all) | simpa using simple_walk_mean_hit_complete_graph)
