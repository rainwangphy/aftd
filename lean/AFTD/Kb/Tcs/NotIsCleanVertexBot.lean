import AFTD.Prelude
import AFTD.Kb.Tcs.IsCleanVertex
import AFTD.Kb.Tcs.SimpleGraphPowerOne

/-!
# not_is_clean_vertex_bot

Topic: graphs   Node: 3fcc1f28d80e

Provenance: helper lemma. folklore

In the empty graph on any vertex type, no vertex is clean with respect to the empty matching.
-/

/-- In the empty graph, no vertex is clean with respect to the empty matching. -/
theorem not_is_clean_vertex_bot {V : Type*} (v : V) : ¬ is_clean_vertex (⊥ : SimpleGraph V) ⊥ v := by first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one | (simp only [is_clean_vertex] at *; first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one)
