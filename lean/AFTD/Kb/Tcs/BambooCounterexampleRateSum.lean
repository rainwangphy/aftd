import AFTD.Prelude
import AFTD.Kb.Tcs.BambooCounterexampleRates

/-!
# bamboo_counterexample_rate_sum

Topic: online_algorithms   Node: c205bbb5e4f9

Provenance: helper lemma. arXiv:2612.39661, Theorem 1

The sum of the rational growth rates in the 2702-bamboo counterexample over all i : Fin 2702 equals 1: ∑ i : Fin 2702, bamboo_counterexample_rates i = 1.
-/

lemma bamboo_counterexample_rate_sum_succ3 (i : Fin 2699) :
    bamboo_counterexample_rates i.succ.succ.succ = 1178 / 13495000 := by
  unfold bamboo_counterexample_rates
  split_ifs with h1 h2 h3
  · exfalso; simp at h1
  · exfalso; simp at h2
  · exfalso; simp at h3
  · rfl

/-- The growth rates in the 2702-bamboo counterexample sum to 1. -/
theorem bamboo_counterexample_rate_sum :
    ∑ i : Fin 2702, bamboo_counterexample_rates i = 1 := by
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ]
  simp_rw [bamboo_counterexample_rate_sum_succ3]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold bamboo_counterexample_rates
  norm_num
