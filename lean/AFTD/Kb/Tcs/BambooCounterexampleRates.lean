import AFTD.Prelude

/-!
# bamboo_counterexample_rates

Topic: online_algorithms   Node: 9174d819371c

Provenance: formalization of a published result. Source: arXiv:2612.39661 Theorem 1

The rational growth rates Fin 2702 → ℚ for the 2702-bamboo counterexample, assigning 519/1250 (0.4152) to index 0, 923/5000 (0.1846) to index 1, 823/5000 (0.1646) to index 2, and 1178/13495000 (0.2356/2699) to all remaining indices i ≥ 3.
-/

/-- The growth rates of the 2702-bamboo counterexample: three fast bamboos of rates 0.4152, 0.1846, 0.1646 and 2699 slow bamboos of rate 0.2356/2699. -/
def bamboo_counterexample_rates : Fin 2702 → ℚ := fun i =>
  if i.val = 0 then 519 / 1250
  else if i.val = 1 then 923 / 5000
  else if i.val = 2 then 823 / 5000
  else 1178 / 13495000
