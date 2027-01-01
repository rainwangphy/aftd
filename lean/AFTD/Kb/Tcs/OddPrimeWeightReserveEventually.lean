import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeReserveComparison
import AFTD.Kb.Tcs.OddPrimeLogWeightBound
import AFTD.Kb.Tcs.OddPrimeCountStrict
import AFTD.Kb.Tcs.OddPrimeCountSparse
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_weight_reserve_eventually

Topic: graphs   Node: b98ede718fed

Provenance: original. Related work: OP-4714, arXiv:2208.08488 Conjecture 25. Sufficient arithmetic estimate for prime groups up to the square root with all common-divisor demands covered.

For all sufficiently large natural n, let S consist of the odd primes r with r² < 2n and J of the primes p with 2p² ≤ n. Give each r in S the real weight w(r) = r^(log(2)/log(2n) − 1). For each r in S the sum of the weights of t in S with t < r is strictly less than the sum over J of the positive parts of 1/p − w(r).
-/

open Filter in
theorem odd_prime_weight_reserve_eventually :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      let J := (Finset.range (2*n)).filter fun p => p.Prime ∧ 2*p*p ≤ n
      let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
      ∀ r ∈ S, (∑ t ∈ S.filter (fun t => t < r), w t) <
        ∑ p ∈ J, max (1 / (p:ℝ) - w r) 0 := by
  obtain ⟨R,hR⟩ := odd_prime_count_sparse
  have big : Tendsto (fun n : ℕ => Real.log (2*(n:ℝ))) atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((big.eventually
    (eventually_ge_atTop (100+10*((R:ℝ)+1)^2))).and (eventually_ge_atTop (2*R*R)))
  refine ⟨N,?_⟩
  intro n hn S J w r hr
  obtain ⟨_,pr,ho,hs⟩ := Finset.mem_filter.mp hr
  obtain ⟨hlog,hsq⟩ := hN _ hn
  let L := Real.log (2*(n:ℝ))
  change 100+10*((R:ℝ)+1)^2 ≤ L at hlog
  have hl : 100 ≤ L := by nlinarith [sq_nonneg ((R:ℝ)+1)]
  have hl0 : 0 < L := by linarith
  have rp : 0 < (r:ℝ) := by exact_mod_cast pr.pos
  have hrl : 2*Real.log r < L := by
    have h := Real.log_lt_log (mul_pos rp rp)
      (show (r:ℝ)*r < 2*n by exact_mod_cast hs)
    rw [Real.log_mul rp.ne' rp.ne'] at h
    exact (two_mul _).trans_lt h
  have bound := odd_prime_log_weight_bound ho.le hs
  let k := ((Nat.primesLE r).erase r).card
  by_cases h : R ≤ r
  · apply odd_prime_reserve_comparison pr ho hs bound.2
    · intro p hp hv
      have pp := (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).2.pos
      have gt : r < 2*p := by
        by_contra! hle
        have le := Nat.mul_le_mul hle hle
        nlinarith
      apply (div_le_div_iff₀ (by positivity : (0:ℝ)<p) rp).mpr
      rw [one_mul]
      exact_mod_cast gt.le
    have hk : 100*(k:ℝ) ≤ r := by
      exact_mod_cast (show 100*k ≤ r from
        (Nat.mul_le_mul_left 100 Finset.card_erase_le).trans (hR r h))
    have h1 : (17/20)*(Real.log r+2)/L ≤ 9/20 := (div_le_iff₀ hl0).mpr (by linarith)
    have h2 : (k:ℝ)*(2/r) ≤ 1/50 := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ rp).mpr (by linarith)
    change (17/20)*(Real.log r+2)/L + (k:ℝ)*(2/r) < 1/2
    linarith only [h1,h2]
  apply odd_prime_reserve_comparison pr ho hs bound.1
  · intro p hp hv
    have he := (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).1
    have le : p ≤ R := by omega
    exact (hv.not_ge ((Nat.mul_le_mul (Nat.mul_le_mul_left 2 le) le).trans hsq)).elim
  have klt : 2*(k:ℝ)+1 ≤ r := by
    exact_mod_cast (show 2*k+1 ≤ r from odd_prime_count_strict pr ho)
  have hle : (r:ℝ) ≤ R := by exact_mod_cast (lt_of_not_ge h).le
  have logle := Real.log_le_sub_one_of_pos rp
  have ak : (k:ℝ) ≤ r := by linarith
  have cost : (17/20)*(Real.log r+2)/L + (k:ℝ)*
      (1/r + (17/20)*(Real.log r/r)/L) < 1/2 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left logle rp.le,
      mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right ak rp.le,
      mul_le_mul_of_nonneg_right klt hl0.le,
      mul_self_le_mul_self rp.le hle]
  exact cost
