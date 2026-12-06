import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvSpWindowScaling
import AFTD.Kb.Physics.CvSpFixedPointDerivatives
import AFTD.Kb.Physics.CvSpInverseWindowScalingLimit
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput

/-!
# cv_sp_tree_window_scaling

Topic: quantum_mechanics   Node: 614792b4fa6b

Provenance: helper lemma. step towards cv_sp_critical_window_asymmetry

Every binary series-parallel tree H with shortest path and minimum cut both at least two admits real r, L, R satisfying cv_sp_window_scaling H r L R.
-/

/-- Every binary series-parallel tree with path length and cut size at least two admits real scaling parameters r, L, R satisfying cv_sp_window_scaling. -/
theorem cv_sp_tree_window_scaling (H : SeriesParallelTree)
    (hpath : 2 ≤ sp_tree_min_path_len H) (hcut : 2 ≤ sp_tree_min_cut_size H) :
    ∃ r L R : ℝ, cv_sp_window_scaling H r L R := by
  obtain ⟨r,L,R,hr,hfix,hL,hLR,hdL,hdR,hbelow,habove⟩ := cv_sp_fixed_point_derivatives H hpath hcut
  exact ⟨r,L,R,hr,hfix,hL,hLR,hdL,hdR,
    cv_sp_inverse_window_scaling_limit H r L R hr hfix hL hLR hdL hdR hbelow habove⟩
