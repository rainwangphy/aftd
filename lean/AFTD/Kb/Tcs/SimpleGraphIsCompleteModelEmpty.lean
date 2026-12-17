import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsCompleteModel
import AFTD.Kb.Tcs.SimpleGraphPowerOne

/-!
# simple_graph_is_complete_model_empty

Topic: graphs   Node: 209db03ec071

Provenance: helper lemma. scout/2612-26943-3t-2-colours-suffice.md:159

For any simple graph G on vertex type V, the empty set ∅ : Finset (Finset V) is a complete model in G.
-/

/-- The empty family is a complete model in any simple graph. -/
theorem simple_graph_is_complete_model_empty {V : Type*} (G : SimpleGraph V) :
    simple_graph_is_complete_model G ∅ := by first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one | (simp only [simple_graph_is_complete_model] at *; first | exact simple_graph_power_one | (apply simple_graph_power_one <;> assumption) | (apply simple_graph_power_one <;> simp_all) | simpa using simple_graph_power_one)
