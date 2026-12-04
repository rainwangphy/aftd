import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.CutSymmetricBlocksMiddleJunctionNotRootMinimum
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cut_rooted_exterior_count_monotone_across_attachment

Topic: graphs   Node: e46b430c0b8a

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Any root in a connected exterior sees at least the rooted count of an attached graph, plus the exterior's original rooted count minus one. Iterating carries the weight of a terminal prefix across intervening gluings.
-/

section
namespace CutFlower1491
open CycleCut1491 CoreCut1491

theorem dominance_transport {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (u v : V) (r : W) (hG : G.Connected) :
    (connected_vertex_subset_count_through G v:ℤ)+(connected_vertex_subset_count_through K r:ℤ)-1 ≤ 
    (connected_vertex_subset_count_through (graph_glue_at_root G K u r) (Sum.inl v):ℤ) := by
  have h := graph_glue_rooted_count G K u v r
  have hp := connected_vertex_subset_count_through_two_pos G v u hG
  have hr := single_positive K r
  have m := mul_nonneg (show 0 ≤ (connected_vertex_subset_count_through_two G v u:ℤ)-1 by omega)
    (show 0 ≤ (connected_vertex_subset_count_through K r:ℤ)-1 by omega)
  linarith only [h,m]

end CutFlower1491
end

theorem cut_rooted_exterior_count_monotone_across_attachment {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (K : SimpleGraph W) (u v : V) (r : W) (hG : G.Connected) :
    (connected_vertex_subset_count_through G v:ℤ)+(connected_vertex_subset_count_through K r:ℤ)-1 ≤ 
    (connected_vertex_subset_count_through (graph_glue_at_root G K u r) (Sum.inl v):ℤ) := by exact CutFlower1491.dominance_transport G K u v r hG
