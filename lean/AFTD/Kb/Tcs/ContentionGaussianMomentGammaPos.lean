import AFTD.Prelude
import AFTD.Kb.Tcs.ContentionGaussianMomentGamma

/-!
# contention_gaussian_moment_gamma_pos

Topic: online_algorithms   Node: d3ba7385a868

Provenance: helper lemma. arXiv:2612.01408, OP-3052

The seven-wise contention constant gamma is strictly positive.
-/

/-- The seven-wise Gaussian moment ladder constant γ is strictly positive. -/
theorem contention_gaussian_moment_gamma_pos : 0 < contention_gaussian_moment_gamma := by
  unfold contention_gaussian_moment_gamma
  have hsq : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have hs : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have h6 : Real.sqrt 6 < 3 := by nlinarith
  have h1 : 0 < 3 - Real.sqrt 6 := by linarith
  have h2 : 0 < 3 + Real.sqrt 6 := by linarith
  have h3 : 0 < Real.sqrt (3 - Real.sqrt 6) := Real.sqrt_pos.2 h1
  have h4 : 0 < Real.sqrt (3 + Real.sqrt 6) := Real.sqrt_pos.2 h2
  positivity
