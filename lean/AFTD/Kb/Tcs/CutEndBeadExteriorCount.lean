import AFTD.Prelude
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# cut_end_bead_exterior_count

Topic: graphs   Node: 530d0dd60b42

Provenance: helper lemma. Terminal reduction for arXiv:2612.00029, section 8.4.

The connected induced set count of an end gadget, a path, a two-root antipodal cycle and an arbitrary rooted exterior glued in this order.
-/

noncomputable def cut_end_bead_exterior_count {V : Type*} [Fintype V] [DecidableEq V]
    (a l k : ℕ) (ha : 2≤a) (hk : 2≤k) (H : SimpleGraph V) (v : V) : ℕ :=
  let P := graph_glue_at_root (cut_end_gadget a ha) (SimpleGraph.pathGraph (l+1))
    ⟨0,by omega⟩ ⟨0,by omega⟩
  let p := graph_glue_right_vertex (⟨0,by omega⟩ : Fin a)
    (⟨0,by omega⟩ : Fin (l+1)) ⟨l,by omega⟩
  let C := graph_glue_at_root P (SimpleGraph.cycleGraph k) p ⟨0,by omega⟩
  let u := graph_glue_right_vertex p (⟨0,by omega⟩ : Fin k) ⟨k/2,by omega⟩
  connected_vertex_subset_count (graph_glue_at_root C H u v)
