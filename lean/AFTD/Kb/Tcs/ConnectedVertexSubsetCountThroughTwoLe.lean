import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# connected_vertex_subset_count_through_two_le

Topic: graphs   Node: f813f4ef94a4

Provenance: helper lemma. Basic bound for two-root connected-set counts.

The count through two vertices is no larger than the count through the first.
-/

theorem connected_vertex_subset_count_through_two_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) (u v : V) :
    connected_vertex_subset_count_through_two G u v ≤ connected_vertex_subset_count_through G u := by
  classical
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  apply Finset.card_le_card
  intro S hS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
  exact ⟨hS.1, hS.2.2⟩
