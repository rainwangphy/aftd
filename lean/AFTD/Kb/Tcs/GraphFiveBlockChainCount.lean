import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# graph_five_block_chain_count

Topic: graphs   Node: a3546c6719a0

Provenance: helper lemma. Five-block path count toward arXiv:2612.00029, Conjecture 1.

The connected-set count of five graphs glued in a path, expressed in terms of the total, rooted, and two-root counts of their blocks.
-/

theorem graph_five_block_chain_count
    {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (GA : SimpleGraph A) (GB : SimpleGraph B) (GC : SimpleGraph C)
    (GD : SimpleGraph D) (GE : SimpleGraph E)
    (a : A) (b0 b1 : B) (c0 c1 : C) (d0 d1 : D) (e : E) :
    let L := graph_glue_at_root GA GB a b0
    let l := graph_glue_right_vertex a b0 b1
    let M := graph_glue_at_root L GC l c0
    let m := graph_glue_right_vertex l c0 c1
    let R := graph_glue_at_root M GD m d0
    let r := graph_glue_right_vertex m d0 d1
    let F := graph_glue_at_root R GE r e
    let rootL : ℤ := (connected_vertex_subset_count_through GB b1 : ℤ) +
      (connected_vertex_subset_count_through_two GB b0 b1 : ℤ) *
        ((connected_vertex_subset_count_through GA a : ℤ)-1)
    let rootM : ℤ := (connected_vertex_subset_count_through GC c1 : ℤ) +
      (connected_vertex_subset_count_through_two GC c0 c1 : ℤ)*(rootL-1)
    let rootR : ℤ := (connected_vertex_subset_count_through GD d1 : ℤ) +
      (connected_vertex_subset_count_through_two GD d0 d1 : ℤ)*(rootM-1)
    (connected_vertex_subset_count F : ℤ) =
      (connected_vertex_subset_count GA : ℤ) + (connected_vertex_subset_count GB : ℤ)-1 +
      ((connected_vertex_subset_count_through GA a : ℤ)-1)*
        ((connected_vertex_subset_count_through GB b0 : ℤ)-1) +
      (connected_vertex_subset_count GC : ℤ)-1 +
      (rootL-1)*((connected_vertex_subset_count_through GC c0 : ℤ)-1) +
      (connected_vertex_subset_count GD : ℤ)-1 +
      (rootM-1)*((connected_vertex_subset_count_through GD d0 : ℤ)-1) +
      (connected_vertex_subset_count GE : ℤ)-1 +
      (rootR-1)*((connected_vertex_subset_count_through GE e : ℤ)-1) := by
  classical
  dsimp only
  simp only [graph_glue_connected_induced_count, graph_glue_right_rooted_count_any]
