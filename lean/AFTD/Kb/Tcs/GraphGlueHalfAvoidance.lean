import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoLe
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# graph_glue_half_avoidance

Topic: graphs   Node: 9905a5a014ee

Provenance: helper lemma. Terminal-block half-avoidance propagation for arXiv:2612.00029, Conjecture 1.

If at most half of the rooted connected sets of K through r also contain z, then after gluing K to any graph H at x, at most half of the rooted connected sets through any H vertex y contain z.
-/

theorem graph_glue_half_avoidance {V W : Type*}
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r z : W) (hz : z ≠ r)
    (half : 2 * connected_vertex_subset_count_through_two K r z ≤
      connected_vertex_subset_count_through K r) :
    2 * connected_vertex_subset_count_through_two (graph_glue_at_root H K x r)
      (Sum.inl y) (Sum.inr ⟨z,hz⟩) ≤
      connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl y) := by
  rw [graph_glue_rooted_pair_count H K x y r z hz]
  have hcount := graph_glue_rooted_count H K x y r
  have hAB : (connected_vertex_subset_count_through_two H y x : ℤ) ≤
      (connected_vertex_subset_count_through H y : ℤ) := by
    exact_mod_cast connected_vertex_subset_count_through_two_le H y x
  have hCD : (2 * connected_vertex_subset_count_through_two K r z : ℤ) ≤
      (connected_vertex_subset_count_through K r : ℤ) := by
    exact_mod_cast half
  have h1 : (connected_vertex_subset_count_through_two H y x : ℤ) *
      (2 * connected_vertex_subset_count_through_two K r z : ℤ) ≤
      (connected_vertex_subset_count_through_two H y x : ℤ) *
      (connected_vertex_subset_count_through K r : ℤ) :=
    mul_le_mul_of_nonneg_left hCD (by positivity)
  have key : (2 * (connected_vertex_subset_count_through_two H y x *
      connected_vertex_subset_count_through_two K r z) : ℤ) ≤
      (connected_vertex_subset_count_through H y : ℤ) +
      (connected_vertex_subset_count_through_two H y x : ℤ) *
        ((connected_vertex_subset_count_through K r : ℤ) - 1) := by
    nlinarith [hAB, h1]
  have hgoal : (2 * (connected_vertex_subset_count_through_two H y x *
      connected_vertex_subset_count_through_two K r z) : ℤ) ≤
      (connected_vertex_subset_count_through (graph_glue_at_root H K x r) (Sum.inl y) : ℤ) := by
    rw [hcount]
    exact key
  exact_mod_cast hgoal
