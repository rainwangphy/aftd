import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeMinCutSize
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs
import AFTD.Kb.Physics.CvSpFixedPointStrictSidedDerivatives
import AFTD.Kb.Physics.CvSpSidedDerivativeOrder

/-!
# cv_sp_fixed_point_derivatives

Topic: quantum_mechanics   Node: 7e3cc39ec491

Provenance: helper lemma. step towards cv_sp_critical_window_asymmetry

For any binary series-parallel tree H with min path length >= 2 and min cut size >= 2, its unique transition fixed point r in (0,1) admits one-sided derivatives 1 < L <= R on the left and right closed half-lines.
-/

/-- Existence of one-sided derivatives 1 < L <= R at the unique transition fixed point of a series-parallel tree. -/
theorem cv_sp_fixed_point_derivatives (H : SeriesParallelTree)
    (hpath : 2 ≤ sp_tree_min_path_len H) (hcut : 2 ≤ sp_tree_min_cut_size H) :
    ∃ r L R : ℝ, r ∈ Set.Ioo 0 1 ∧ cv_eval H r = r ∧ 1 < L ∧ L ≤ R ∧
      HasDerivWithinAt (cv_eval H) L (Set.Iic r) r ∧
      HasDerivWithinAt (cv_eval H) R (Set.Ici r) r ∧
      (∀ t : ℝ, 0 < t → t < r → cv_eval H t < t) ∧
      (∀ t : ℝ, r < t → t < 1 → t < cv_eval H t) := by
  obtain ⟨r,L,R,hr,hfix,hL,_,hdL,hdR,hbelow,habove⟩ :=
    cv_sp_fixed_point_strict_sided_derivatives H hpath hcut
  exact ⟨r,L,R,hr,hfix,hL,cv_sp_sided_derivative_order H r L R hr hdL hdR,
    hdL,hdR,hbelow,habove⟩
