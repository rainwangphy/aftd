import AFTD.Prelude
import AFTD.Kb.ProbabilityStatistics.GaussianThreeCenterDistortion

/-!
# gaussian_three_center_distortion_nonneg

Topic: estimation   Node: 9e95b08610c7

Provenance: helper lemma. folklore

For any positive variance ratio $t > 0$ and any finite set of centers $C \subset \mathbb{R}^2$, the mean squared quantization error $D_t(C) = \text{gaussian\_three\_center\_distortion } t\ ht\ C$ is non-negative.
-/

/-- The mean squared quantization error for a Gaussian three-center quantizer is non-negative. -/
theorem gaussian_three_center_distortion_nonneg (t : ℝ) (ht : 0 < t) (C : Finset (ℝ × ℝ)) :
    0 ≤ gaussian_three_center_distortion t ht C := by
  unfold gaussian_three_center_distortion
  apply MeasureTheory.integral_nonneg
  intro x
  split_ifs with h
  · apply Finset.le_inf'
    intro c hc
    positivity
  · rfl
