import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionFirstFourOrderPlateau
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# marginal_only_contention_five_wise_asymptotics

Topic: online_algorithms   Node: 42b2a2ccb15b

Provenance: formalization of a published result. Source: OP-3052

As capacity k tends to infinity, sqrt(k) times one minus the five-wise marginal-only contention resolution value c_5(k) converges to 1/2.
-/

/-- As capacity k tends to infinity, the five-wise contention resolution shortfall sqrt(k)*(1-c_5(k)) tends to 1/2. -/
theorem marginal_only_contention_five_wise_asymptotics :
    Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ) * (1 - prior_blind_uniform_contention_value 5 k))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by first | exact prior_blind_contention_first_four_order_plateau | (apply prior_blind_contention_first_four_order_plateau <;> assumption) | (apply prior_blind_contention_first_four_order_plateau <;> simp_all) | simpa using prior_blind_contention_first_four_order_plateau | (simp only [prior_blind_uniform_contention_value] at *; first | exact prior_blind_contention_first_four_order_plateau | (apply prior_blind_contention_first_four_order_plateau <;> assumption) | (apply prior_blind_contention_first_four_order_plateau <;> simp_all) | simpa using prior_blind_contention_first_four_order_plateau)
