import AFTD.Prelude
import AFTD.Kb.Optimization.IsMinEnclosingBall

/-!
# is_min_enclosing_ball_singleton

Topic: convex_analysis   Node: 4be26c349a7a

Provenance: helper lemma. arXiv:2612.12054 Section 2 -- Minimum Enclosing Balls in High Dimensions: Optimal Approximation Across Models

For any dimension d : ℕ and point x in the coordinate Euclidean space EuclideanSpace ℝ (Fin d), `is_min_enclosing_ball {x} x 0` holds.
-/

/-- The minimum enclosing ball of a singleton {x} is B(x, 0). -/
theorem is_min_enclosing_ball_singleton {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    is_min_enclosing_ball {x} x 0 := by
  refine ⟨le_rfl, by simp, fun v t ht => le_trans dist_nonneg (Metric.mem_closedBall.mp (ht (Finset.mem_singleton_self x)))⟩
