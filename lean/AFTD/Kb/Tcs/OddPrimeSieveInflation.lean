import AFTD.Prelude

/-!
# odd_prime_sieve_inflation

Topic: graphs   Node: 05fb73703779

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For 0 ≤ t ≤ 1/2, the inequality 1+t/3 ≤ (1−t/3)2^t holds.
-/

theorem odd_prime_sieve_inflation {t : ℝ} (ht : 0 ≤ t) (hm : t ≤ 1/2) :
    1+t/3 ≤ (1-t/3) * (2:ℝ)^t := by
  have lg : (69:ℝ)/100 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have approx : 1+(69/100)*t+((69/100)*t)^2/2 ≤ (2:ℝ)^t := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have z := Real.sum_le_exp_of_nonneg (show 0 ≤ (69/100)*t by positivity) 3
    norm_num [Finset.sum_range_succ,Nat.factorial] at z
    exact le_trans (by linarith only [z]) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right lg ht))
  have pp : 0 ≤ 1-t/3 := by linarith only [hm]
  have sq : t^2 ≤ 1/4 := by nlinarith only [ht,hm]
  linarith only [ht,sq_nonneg t,mul_le_mul_of_nonneg_left approx pp,
    mul_le_mul_of_nonneg_left sq ht]
