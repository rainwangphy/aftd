import AFTD.Prelude
import AFTD.Kb.Tcs.GraphStrongChromaticIndex
import AFTD.Kb.Tcs.GraphCompatibilityGraph
import AFTD.Kb.Tcs.SimpleGraphPowerOne

/-!
# graph_strong_chromatic_index_bot

Topic: graphs   Node: cc67f893fd4a

Provenance: helper lemma. arXiv:2612.09046 Section 1

The strong chromatic index of the empty graph on any vertex type is 0.
-/

/-- The strong chromatic index of the empty graph is 0. -/
theorem graph_strong_chromatic_index_bot {V : Type*} : graph_strong_chromatic_index (⊥ : SimpleGraph V) = 0 := by first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one | (simp only [graph_strong_chromatic_index] at *; first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one)
