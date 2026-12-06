import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval

/-!
# cv_sp_inverse_window_input

Topic: quantum_mechanics   Node: 1249bba48b95

Provenance: original. Related work: He, Hou, Shu and Zhao, arXiv:2612.01750v1, Theorem 4.27, Corollary 4.28 and Example 4.29; AFTD OP-3057.

For a finite binary series-parallel tree H, natural n and real target y, take the real infimum of the set of inputs t in [0,1] for which the n-fold iterate of cv_eval H at t is at least y.
-/

noncomputable def cv_sp_inverse_window_input (H : SeriesParallelTree) (n : ℕ) (y : ℝ) : ℝ := sInf {t : ℝ | t ∈ Set.Icc 0 1 ∧ y ≤ ((cv_eval H)^[n]) t}
