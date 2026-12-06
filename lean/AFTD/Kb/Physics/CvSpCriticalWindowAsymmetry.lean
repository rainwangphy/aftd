import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvSpWindowScaling
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Physics.CvDiamondTreeFixedPointExists
import AFTD.Kb.Physics.CvSpTreeWindowScaling
import AFTD.Kb.Physics.CvSpFixedPointDerivatives
import AFTD.Kb.Physics.CvSpInverseWindowScalingLimit
import AFTD.Kb.Physics.CvSpDiamondWindowAsymmetry

/-!
# cv_sp_critical_window_asymmetry

Topic: quantum_mechanics   Node: 4ffd1e745649

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.27, Corollary 4.28 and Example 4.29; AFTD OP-3057.

Every binary series-parallel tree H with shortest path and minimum cut both at least two admits real r,L,R satisfying cv_sp_window_scaling: an interior fixed point with left and right derivatives 1<L≤R and strictly positive finite asymptotic constants for its two inverse windows at every other interior target. Moreover there exists a single interior fixed point r of cv_eval cv_diamond_tree such that for every natural k some tree H with both bounds has cv_sp_window_scaling H r L R for some L,R with L^k<R.
-/

theorem cv_sp_critical_window_asymmetry :
    (∀ H : SeriesParallelTree, 2 ≤ sp_tree_min_path_len H → 2 ≤ sp_tree_min_cut_size H →
      ∃ r L R : ℝ, cv_sp_window_scaling H r L R) ∧
    (∃ r : ℝ, r ∈ Set.Ioo 0 1 ∧ cv_eval cv_diamond_tree r = r ∧
      ∀ k : ℕ, ∃ (H : SeriesParallelTree) (L R : ℝ),
        2 ≤ sp_tree_min_path_len H ∧ 2 ≤ sp_tree_min_cut_size H ∧
        cv_sp_window_scaling H r L R ∧ L^k < R) := by
  obtain ⟨r,hr,hfix⟩ := cv_diamond_tree_fixed_point_exists
  exact ⟨cv_sp_tree_window_scaling,r,hr,hfix,cv_sp_diamond_window_asymmetry r hr hfix⟩
