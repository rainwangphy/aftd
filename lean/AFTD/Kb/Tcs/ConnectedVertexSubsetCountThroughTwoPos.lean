import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# connected_vertex_subset_count_through_two_pos

Topic: graphs   Node: df40894092e0

Provenance: helper lemma. Nonzero two-root connected-set count for finite connected graphs.

Any two vertices of a finite connected graph belong to at least one connected induced vertex set.
-/

theorem connected_vertex_subset_count_through_two_pos {V : Type*} [Fintype V]
    (G : SimpleGraph V) (r z : V) (hG : G.Connected) :
    0 < connected_vertex_subset_count_through_two G r z := by
  classical
  unfold connected_vertex_subset_count_through_two
  apply Finset.card_pos.mpr
  refine ⟨Finset.univ,?_⟩
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have heq : ((Finset.univ : Finset V) : Set V) = Set.univ := by
    ext v
    simp
  rw [heq]
  exact (SimpleGraph.induceUnivIso G).connected_iff.mpr hG
