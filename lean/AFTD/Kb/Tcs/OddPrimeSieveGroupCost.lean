import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeSieveInflation

/-!
# odd_prime_sieve_group_cost

Topic: graphs   Node: 85a4a7e46e3e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

If p is prime, p ≤ r and r² < 2n, set L = log(2n). Then (1+log r/(3L))/r ≤ (1−log p/(3L)) r^(log(2)/L−1).
-/

theorem odd_prime_sieve_group_cost {n p r : ℕ} (hp : p.Prime) (pr : p ≤ r)
    (small : r*r < 2*n) :
    (1 + (Real.log r / Real.log (2*(n:ℝ)))/3)/r ≤
      (1 - (Real.log p / Real.log (2*(n:ℝ)))/3) *
        (r:ℝ)^(Real.log 2 / Real.log (2*n) - 1) := by
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have rr : (p:ℝ) ≤ r := by exact_mod_cast pr
  have rp := zero_lt_one.trans (pp.trans_le rr)
  let L := Real.log (2*(n:ℝ))
  have lr : 0 < Real.log r := Real.log_pos (pp.trans_le rr)
  have bd : 2*Real.log r < L := by
    have b := Real.log_lt_log (mul_pos rp rp) (show (r:ℝ)*r < 2*n by exact_mod_cast small)
    rw [Real.log_mul rp.ne' rp.ne'] at b
    exact (two_mul _).trans_lt b
  have lp : 0 < L := by linarith
  have cmp := div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans pp) rr) lp.le
  have eq : (r:ℝ)^(Real.log 2/L) = (2:ℝ)^(Real.log r/L) := by
    rw [Real.rpow_def_of_pos rp,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [Real.rpow_sub_one rp.ne',← mul_div_assoc,eq]
  apply div_le_div_of_nonneg_right _ rp.le
  refine le_trans (odd_prime_sieve_inflation (div_nonneg lr.le lp.le)
    ((div_le_iff₀ lp).mpr (by linarith only [bd]))) ?_
  exact mul_le_mul_of_nonneg_right (by linarith only [cmp]) (by positivity)
