import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough

/-!
# connected_vertex_subset_count_through_two_refl

Topic: graphs   Node: 6b90363e073d

Provenance: helper lemma. Sanity check for the two-root connected-set count.

The count through a vertex twice equals the count through that vertex once.
-/

theorem connected_vertex_subset_count_through_two_refl {V : Type*} [Fintype V]
    (G : SimpleGraph V) (v : V) :
    connected_vertex_subset_count_through_two G v v = connected_vertex_subset_count_through G v := by
  classical
  unfold connected_vertex_subset_count_through_two connected_vertex_subset_count_through
  congr 1
  ext S
  simp
