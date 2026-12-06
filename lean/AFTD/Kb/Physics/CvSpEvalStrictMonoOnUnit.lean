import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvEvalZero
import AFTD.Kb.Physics.CvEvalOne
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs

/-!
# cv_sp_eval_strict_mono_on_unit

Topic: quantum_mechanics   Node: adcea0893a5a

Provenance: helper lemma. Inverse-orbit reconstruction for OP-3076

For every finite binary series-parallel CV motif, its evaluation map is strictly increasing on the closed unit interval.
-/

open Set Filter
open scoped Topology
open cv_negativity_hierarchical_unique_transition_sp_motifs

namespace CVInverseGeometry
theorem strict_interior (H : SeriesParallelTree) (x y : ℝ)
    (hx0 : 0<x) (hxy : x<y) (hy1 : y<1) : cv_eval H x<cv_eval H y := by
  have hx1 : x<1 := lt_trans hxy hy1
  have hy0 : 0<y := lt_trans hx0 hxy
  have xf := pos_lt_one H x hx0 hx1
  have yf := pos_lt_one H y hy0 hy1
  have qx := Q_pos H x hx0 hx1
  have qle := Q_weak_mono H x y hx0 hxy hy1
  have xx : 0<x/(1-x) := by positivity
  have yy : 0<y/(1-y) := by positivity
  have xxy : x/(1-x)<y/(1-y) := by
    rw [div_lt_div_iff₀ (by linarith : 0<1-x) (by linarith : 0<1-y)]
    nlinarith
  have inc : cvQ H x*(x/(1-x)) < cvQ H y*(y/(1-y)) := by
    exact (mul_lt_mul_of_pos_left xxy qx).trans_le (mul_le_mul_of_nonneg_right qle yy.le)
  have eqx : cvQ H x*(x/(1-x)) = cv_eval H x/(1-cv_eval H x) := by
    unfold cvQ
    rw [div_mul_cancel₀ _ (ne_of_gt xx)]
  have eqy : cvQ H y*(y/(1-y)) = cv_eval H y/(1-cv_eval H y) := by
    unfold cvQ
    rw [div_mul_cancel₀ _ (ne_of_gt yy)]
  rw [eqx,eqy,div_lt_div_iff₀ (by linarith : 0<1-cv_eval H x) (by linarith : 0<1-cv_eval H y)] at inc
  nlinarith
end CVInverseGeometry
open CVInverseGeometry

theorem cv_sp_eval_strict_mono_on_unit (H : SeriesParallelTree) : StrictMonoOn (cv_eval H) (Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  by_cases hx0 : x=0
  · subst x
    rw [cv_eval_zero]
    by_cases hy1 : y=1
    · subst y; rw [cv_eval_one]; norm_num
    · exact (pos_lt_one H y (by linarith) (lt_of_le_of_ne hy.2 hy1)).1
  · have hx0' : 0<x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    by_cases hy1 : y=1
    · subst y; rw [cv_eval_one]; exact (pos_lt_one H x hx0' (by linarith)).2
    · exact strict_interior H x y hx0' hxy (lt_of_le_of_ne hy.2 hy1)
