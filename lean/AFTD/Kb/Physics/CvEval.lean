import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvParallel

/-!
# cv_eval

Topic: quantum_mechanics   Node: d19d296d8d29

Provenance: formalization of a published result. Source: arXiv:2612.01750

The evaluation function cv_eval H t of a series-parallel reduction tree H at leaf value t, defined recursively by t at a leaf, product cv_eval t1 t * cv_eval t2 t at a series node, and cv_parallel (cv_eval t1 t) (cv_eval t2 t) at a parallel node.
-/

/-- Continuous-variable ratio-negativity evaluation function of a series-parallel tree at leaf value t. -/
noncomputable def cv_eval : SeriesParallelTree → ℝ → ℝ
  | .leaf, t => t
  | .series t1 t2, t => cv_eval t1 t * cv_eval t2 t
  | .parallel t1 t2, t => cv_parallel (cv_eval t1 t) (cv_eval t2 t)
