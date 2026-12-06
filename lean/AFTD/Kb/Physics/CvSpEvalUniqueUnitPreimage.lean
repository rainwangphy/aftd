import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvEvalZero
import AFTD.Kb.Physics.CvEvalOne
import AFTD.Kb.Physics.CvNegativityInteriorFixedPointExists
import AFTD.Kb.Physics.CvSpEvalStrictMonoOnUnit

/-!
# cv_sp_eval_unique_unit_preimage

Topic: quantum_mechanics   Node: 3fb25811612f

Provenance: helper lemma. Inverse-orbit reconstruction for OP-3076

Every target in the closed unit interval has exactly one preimage in that interval under the evaluation map of a finite binary series-parallel CV motif.
-/

open Set

theorem cv_sp_eval_unique_unit_preimage (H : SeriesParallelTree) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    ∃! x : ℝ, x∈Icc 0 1 ∧ cv_eval H x=y := by
  have hcont := cv_negativity_interior_fixed_point_exists_cv_eval_continuousOn H
  have image := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num) hcont
  have hy' : y∈Icc (cv_eval H 0) (cv_eval H 1) := by simpa [cv_eval_zero,cv_eval_one] using hy
  obtain ⟨x,hx,hxy⟩ := image hy'
  refine ⟨x,⟨hx,hxy⟩,?_⟩
  intro z hz
  exact (cv_sp_eval_strict_mono_on_unit H).injOn hz.1 hx (hz.2.trans hxy.symm)
