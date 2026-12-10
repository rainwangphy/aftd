import AFTD.Prelude
import AFTD.Kb.Tcs.MstMaxComparisonDepth
import AFTD.Kb.Tcs.ComparisonDepthLowerBoundForSeparatedProduct
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.MstTreeOptimalOfSameEdgeOrder
import AFTD.Kb.Tcs.MstSolverIfEdgeOrderInvariant
import AFTD.Kb.Tcs.MstMaxDepthSuperadditiveIfSolversExist

/-!
# mst_max_comparison_depth_superadditive

Topic: algorithms   Node: 64bc0f0d3ff8

Provenance: helper lemma. arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

For any two natural edge counts, the worst-case optimal deterministic comparison depth for the minimum spanning tree at their sum is at least the sum of the two worst-case optimal depths.
-/

theorem mst_max_comparison_depth_superadditive (a b : ℕ) :
    mst_max_comparison_depth a + mst_max_comparison_depth b ≤ mst_max_comparison_depth (a+b) := by
  exact mst_max_depth_superadditive_if_solvers_exist (fun _ _ G edges hG =>
    mst_solver_if_edge_order_invariant G edges hG (fun T hT ht w v h hw =>
      mst_tree_optimal_of_same_edge_order G T hT ht w v h hw)) a b
