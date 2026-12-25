import AFTD.Prelude
import AFTD.Kb.Tcs.BambooCounterexampleRates

/-!
# bamboo_counterexample_rate_nonneg

Topic: online_algorithms   Node: 9bc286bb852a

Provenance: helper lemma. arXiv:2612.39661, Theorem 1

Every bamboo growth rate in the 2702-bamboo counterexample is non-negative: for all i : Fin 2702, 0 ≤ bamboo_counterexample_rates i.
-/

/-- Every growth rate in the 2702-bamboo counterexample is non-negative. -/
theorem bamboo_counterexample_rate_nonneg (i : Fin 2702) :
    0 ≤ bamboo_counterexample_rates i := by
  unfold bamboo_counterexample_rates
  split_ifs <;> norm_num
