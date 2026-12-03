import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# graph_root_rehang_connected_set_difference

Topic: graphs   Node: dee27b67842f

Provenance: helper lemma. Root re-hanging formula, arXiv:2612.00029, Lemma 32.

If K rooted at r is attached to H at x or y, the first minus the second connected induced-set count equals (h(K,r)-1)(h(H,x)-h(H,y)).
-/

theorem graph_root_rehang_connected_set_difference {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W) :
    (connected_vertex_subset_count (graph_glue_at_root H K x r) : ℤ) -
      (connected_vertex_subset_count (graph_glue_at_root H K y r) : ℤ) =
    ((connected_vertex_subset_count_through K r : ℤ)-1) *
      ((connected_vertex_subset_count_through H x : ℤ)-
       (connected_vertex_subset_count_through H y : ℤ)) := by
  rw [graph_glue_connected_induced_count H K x r,
      graph_glue_connected_induced_count H K y r]
  ring
