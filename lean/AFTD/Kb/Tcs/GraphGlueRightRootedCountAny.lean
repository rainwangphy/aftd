import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueRightRootedCount
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoRefl
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# graph_glue_right_rooted_count_any

Topic: graphs   Node: a48712047b37

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

The rooted count on the right side of a one-root gluing, allowing the second root to equal the glued root.
-/

theorem graph_glue_right_rooted_count_any {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x : V) (r z : W) :
    (connected_vertex_subset_count_through (graph_glue_at_root H K x r)
      (graph_glue_right_vertex x r z) : ℤ) =
      (connected_vertex_subset_count_through K z : ℤ) +
      (connected_vertex_subset_count_through_two K r z : ℤ) *
        ((connected_vertex_subset_count_through H x : ℤ)-1) := by
  classical
  by_cases hz : z=r
  · subst z
    rw [connected_vertex_subset_count_through_two_refl]
    simp only [graph_glue_right_vertex, dite_true]
    rw [graph_glue_rooted_count_product, Nat.cast_mul]
    ring
  · simpa [graph_glue_right_vertex,hz] using graph_glue_right_rooted_count H K x r z hz
