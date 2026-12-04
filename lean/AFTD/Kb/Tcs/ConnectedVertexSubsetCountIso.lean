import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsoInducedConnectedIff
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# connected_vertex_subset_count_iso

Topic: graphs   Node: f2a23a8ab230

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

Graph isomorphisms preserve the number of connected induced vertex sets.
-/

theorem connected_vertex_subset_count_iso {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (e : G ≃g H) :
    connected_vertex_subset_count G = connected_vertex_subset_count H := by
  classical
  unfold connected_vertex_subset_count
  apply Finset.card_bijective e.toEquiv.finsetCongr e.toEquiv.finsetCongr.bijective
  intro S
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Equiv.finsetCongr_apply]
  exact graph_iso_induced_connected_iff G H e S
