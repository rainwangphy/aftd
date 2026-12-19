import AFTD.Prelude
import AFTD.Kb.Tcs.ContentionGaussianMomentGamma
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePartTwo
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallUpperAsymptotic
import AFTD.Kb.Tcs.PriorBlindUniformContentionShortfallLowerAsymptotic
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart

/-!
# marginal_only_contention_seven_wise_asymptotics

Topic: online_algorithms   Node: 0448c20eb388

Provenance: formalization of a published result. Source: arXiv:2612.01408, OP-3052

As capacity k tends to infinity, sqrt(k) times one minus the seven-wise marginal-only contention resolution value c_7(k) converges to gamma.
-/

/-- As capacity k tends to infinity, the seven-wise contention resolution shortfall sqrt(k)*(1-c_7(k)) tends to γ. -/
theorem marginal_only_contention_seven_wise_asymptotics :
    Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value 7 k))
      Filter.atTop (nhds contention_gaussian_moment_gamma) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hε : (0:ℝ) < (contention_gaussian_moment_gamma - a) / 2 := by linarith
    have h := prior_blind_uniform_contention_shortfall_lower_asymptotic 7 (by norm_num)
      ((contention_gaussian_moment_gamma - a) / 2) hε
    simp only [show (7 + 1) / 4 = 2 by norm_num, even_normal_quadrature_positive_part_two] at h
    filter_upwards [h] with k hk
    linarith
  · intro a ha
    have hε : (0:ℝ) < (a - contention_gaussian_moment_gamma) / 2 := by linarith
    have h := prior_blind_uniform_contention_shortfall_upper_asymptotic 7 (by norm_num)
      ((a - contention_gaussian_moment_gamma) / 2) hε
    simp only [show (7 + 1) / 4 = 2 by norm_num, even_normal_quadrature_positive_part_two] at h
    filter_upwards [h] with k hk
    linarith
