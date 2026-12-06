import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvSpWindowScaling
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvDiamondTreeFixedPointExists
import AFTD.Kb.Physics.CvSpTreeWindowScaling
import AFTD.Kb.Physics.CvSpDiamondDecorationSlopeRecurrence
import AFTD.Kb.Physics.CvSpDiamondDecorationStructure
import AFTD.Kb.Physics.CvDiamondMultiplierBounds
import AFTD.Kb.Physics.CvWindowMultiplierRecurrenceSeparation
import AFTD.Kb.Physics.CvSpFixedPointStrictSidedDerivatives
import AFTD.Kb.Physics.CvSpInverseWindowScalingLimit
import AFTD.Kb.Physics.CvSpDiamondArbitrarySlopeGap
import AFTD.Kb.Physics.CvSpInverseWindowOrbitDynamics
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput

/-!
# cv_sp_diamond_window_asymmetry

Topic: quantum_mechanics   Node: ba73f7369059

Provenance: helper lemma. step towards cv_sp_critical_window_asymmetry

At the diamond interior fixed point r, for every natural k there exists a series-parallel tree H with min path and cut >= 2 such that cv_sp_window_scaling H r L R holds with L^k < R.
-/

/-- Arbitrary asymmetry between left and right window scaling multipliers at the diamond fixed point. -/
theorem cv_sp_diamond_window_asymmetry (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval cv_diamond_tree r = r) :
    ∀ k : ℕ, ∃ (H : SeriesParallelTree) (L R : ℝ),
      2 ≤ sp_tree_min_path_len H ∧ 2 ≤ sp_tree_min_cut_size H ∧
      cv_sp_window_scaling H r L R ∧ L^k < R := by
  intro k
  obtain ⟨H,L,R,hp,hc,hH,hL,hLR,hdL,hdR,hgap⟩ := cv_sp_diamond_arbitrary_slope_gap r hr hfix k
  obtain ⟨s,hs0,hs1,_,hbelow,habove⟩ := cv_negativity_hierarchical_unique_transition_sp_motifs H hp hc
  have eqr : r = s := cv_sp_inverse_window_orbit_dynamics_fixed_point_unique H s hbelow habove r hr hH
  subst s
  exact ⟨H,L,R,hp,hc,⟨hr,hH,hL,hLR,hdL,hdR,
    cv_sp_inverse_window_scaling_limit H r L R hr hH hL hLR hdL hdR hbelow habove⟩,hgap⟩
