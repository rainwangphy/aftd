import AFTD.Prelude
import AFTD.Kb.Tcs.ContentionGaussianMomentGamma
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.MarginalOnlyContentionFiveWiseAsymptotics
import AFTD.Kb.Tcs.MarginalOnlyContentionSevenWiseAsymptotics

/-!
# marginal_only_contention_gaussian_moment_phase_ladder

Topic: online_algorithms   Node: d40e8f96a6c1

Provenance: formalization of a published result. Source: arXiv:2612.01408, OP-3052

As capacity k tends to infinity, sqrt(k) * (1 - c_5(k)) converges to 1/2 and sqrt(k) * (1 - c_7(k)) converges to gamma, where c_t(k) is the t-wise marginal-only uniform contention resolution value.
-/

/-- In marginal-only contention resolution, sqrt(k)*(1-c_5(k)) tends to 1/2 and sqrt(k)*(1-c_7(k)) tends to γ as k -> infty. -/
theorem marginal_only_contention_gaussian_moment_phase_ladder :
    (Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value 5 k))
      Filter.atTop (nhds (1 / 2 : ℝ))) ∧
    (Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value 7 k))
      Filter.atTop (nhds contention_gaussian_moment_gamma)) := ⟨marginal_only_contention_five_wise_asymptotics, marginal_only_contention_seven_wise_asymptotics⟩
