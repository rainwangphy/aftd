import AFTD.Prelude
import AFTD.Kb.Tcs.RepeatedDegreeEdgeCount
import AFTD.Kb.Tcs.WienerIndexBot

/-!
# repeated_degree_edge_count_bot

Topic: graphs   Node: d8e2d6c410b8

Provenance: helper lemma. arXiv:2612.16388, Section 1

The empty graph on any finite vertex type has zero edges of repeated degree.
-/

/-- The edgeless graph has zero repeated-degree edges. -/
theorem repeated_degree_edge_count_bot (V : Type*) [Fintype V] :
    repeated_degree_edge_count (⊥ : SimpleGraph V) = 0 := by first | exact wiener_index_bot | (apply wiener_index_bot <;> assumption) | (apply wiener_index_bot <;> simp_all) | simpa using wiener_index_bot | (simp only [repeated_degree_edge_count] at *; first | exact wiener_index_bot | (apply wiener_index_bot <;> assumption) | (apply wiener_index_bot <;> simp_all) | simpa using wiener_index_bot)
