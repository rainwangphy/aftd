import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_diamond_multiplier_bounds

Topic: quantum_mechanics   Node: df97a9da127d

Provenance: helper lemma. Exact slope recurrence bounds for OP-3076

At any interior fixed point of the diamond, the fixed-point cubic holds and the two slope-recurrence coefficients satisfy the strict bounds needed for unbounded asymmetry.
-/

theorem cv_diamond_multiplier_bounds (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval cv_diamond_tree r = r) :
    r^3+r^2=1 ∧ 1<2*r^2 ∧ 0<2*r^4 ∧ 2*r^2+4*(2*r^4)<4 := by
  have hval : cv_eval cv_diamond_tree r = (r*r) / (r*r + (1-r*r)*(1-r*r)) := by
    simp only [cv_diamond_tree, cv_eval, cv_parallel, max_self]
  rw [hval] at hfix
  have hrpos : 0 < r := hr.1
  have hrlt1 : r < 1 := hr.2
  have hden : r*r + (1-r*r)*(1-r*r) ≠ 0 := by
    nlinarith [sq_nonneg r, sq_nonneg (1-r*r)]
  have h_eq : r^2 + (1-r^2)^2 = r := by
    field_simp at hfix
    nlinarith [hfix]
  have hfac : (r-1)*(r^3+r^2-1) = 0 := by nlinarith [h_eq]
  have hr1 : r - 1 ≠ 0 := by linarith
  have h3 : r^3+r^2=1 := by
    have := (mul_eq_zero.mp hfac).resolve_left hr1
    linarith
  refine ⟨h3, ?_, ?_, ?_⟩
  · nlinarith [h3, hrpos, hrlt1]
  · nlinarith [h3, hrpos, hrlt1]
  · nlinarith [h3, hrpos, hrlt1]
