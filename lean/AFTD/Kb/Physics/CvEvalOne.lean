import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval

/-!
# cv_eval_one

Topic: quantum_mechanics   Node: 03ce9ba0c5c2

Provenance: helper lemma. arXiv:2612.01750

For every series-parallel tree H, the continuous-variable evaluation function cv_eval H fixes 1: cv_eval H 1 = 1.
-/

/-- The continuous-variable evaluation function fixes 1 for any series-parallel tree. -/
theorem cv_eval_one (H : SeriesParallelTree) : cv_eval H 1 = 1 := by
  induction H with
  | leaf => rfl
  | series t1 t2 ih1 ih2 => simp [cv_eval, ih1, ih2]
  | parallel t1 t2 ih1 ih2 => simp [cv_eval, ih1, ih2, cv_parallel]
