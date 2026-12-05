import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval

/-!
# cv_eval_zero

Topic: quantum_mechanics   Node: 15808eac53f7

Provenance: helper lemma. arXiv:2612.01750

For every series-parallel tree H, the continuous-variable evaluation function cv_eval H vanishes at zero: cv_eval H 0 = 0.
-/

/-- The continuous-variable evaluation function vanishes at t = 0 for any series-parallel tree. -/
theorem cv_eval_zero (H : SeriesParallelTree) : cv_eval H 0 = 0 := by
  induction H with
  | leaf => rfl
  | series t1 t2 ih1 ih2 => simp [cv_eval, ih1, ih2]
  | parallel t1 t2 ih1 ih2 => simp [cv_eval, ih1, ih2, cv_parallel]
