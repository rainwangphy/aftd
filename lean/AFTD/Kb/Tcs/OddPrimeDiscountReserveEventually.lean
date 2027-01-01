import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeCountStrict
import AFTD.Kb.Tcs.OddPrimeCountSparse
import AFTD.Kb.Tcs.OddPrimeLogWeightBound
import AFTD.Kb.Tcs.OddPrimeReserveMargin
import AFTD.Kb.Tcs.OddPrimeDiscountCost
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_discount_reserve_eventually

Topic: graphs   Node: d042ffb16685

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

There is a natural H ≥ 2 such that for all sufficiently large n the following holds. Put w(t) = t^(log(2)/log(2n) − 1) and c(p) = (1−1/max(H,p))/p. For every odd prime r with r² < 2n the sum of w over the smaller odd primes plus 1/(H+1) is less than the sum of the positive parts of c(p)−w(r) over primes p with 2p² ≤ n.
-/

open Filter in
theorem odd_prime_discount_reserve_eventually :
    ∃ H : ℕ, 2 ≤ H ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      let J := (Finset.range (2*n)).filter fun p => p.Prime ∧ 2*p*p ≤ n
      let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
      ∀ r ∈ S, (∑ t ∈ S.filter (fun t => t < r), w t) + 1/((H:ℝ)+1) <
        ∑ p ∈ J, max ((1 - 1/max (H:ℝ) (p:ℝ))/p - w r) 0 := by
  obtain ⟨R,hR⟩ := odd_prime_count_sparse
  let T := 1000*(R+1)
  let H := T*T
  have ht : 1000 ≤ T := by dsimp only [T]; omega
  have hT : 0 < T := by omega
  have htH : T ≤ H := Nat.le_mul_of_pos_right _ hT
  have tp : 0 < (T:ℝ) := by exact_mod_cast hT
  have tt : (T:ℝ) = 1000*((R:ℝ)+1) := by simp [T]
  refine ⟨H,by omega,?_⟩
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
  have hl : 100 ≤ L := by linarith only [hlog,sq_nonneg ((R:ℝ)+1)]
  have hl0 : 0 < L := by linarith
  have rp : 0 < (r:ℝ) := by exact_mod_cast pr.pos
  have hrl : 2*Real.log r < L := by
    have h := Real.log_lt_log (mul_pos rp rp)
      (show (r:ℝ)*r < 2*n by exact_mod_cast hs)
    rw [Real.log_mul rp.ne' rp.ne'] at h
    exact (two_mul _).trans_lt h
  have bound := odd_prime_log_weight_bound ho.le hs
  let k := ((Nat.primesLE r).erase r).card
  have slack : (∑ t ∈ S.filter (fun t => t < r), w t) + 10/(T:ℝ) <
      ∑ p ∈ J, max (1 / (p:ℝ) - w r) 0 := by
    by_cases h : R ≤ r
    · apply odd_prime_reserve_margin pr ho hs bound.2
      · intro p hp hv
        have pp := (Nat.mem_primesLE.mp (Finset.mem_erase.mp hp).2).2.pos
        have gt : r < 2*p := by
          by_contra! hle
          have le := Nat.mul_le_mul hle hle
          linarith only [hs,hv,le]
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
      change (17/20)*(Real.log r+2)/L + (k:ℝ)*(2/r) + 10/(T:ℝ) < 1/2
      have h3 : 10/(T:ℝ) ≤ 1/100 := (div_le_iff₀ tp).mpr (by linarith)
      linarith only [h1,h2,h3]
    apply odd_prime_reserve_margin pr ho hs bound.1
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
        (1/r + (17/20)*(Real.log r/r)/L) + 1/(100*(r:ℝ)) < 1/2 := by
      field_simp
      linarith only [hlog,hle,(Nat.cast_nonneg k : (0:ℝ) ≤ k),(Nat.cast_nonneg R : (0:ℝ) ≤ R),sq_nonneg (R:ℝ),
        mul_le_mul_of_nonneg_left logle rp.le,
        mul_le_mul_of_nonneg_left logle (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right ak rp.le,
        mul_le_mul_of_nonneg_right klt hl0.le,
        mul_self_le_mul_self rp.le hle]
    have small : 10/(T:ℝ) ≤ 1/(100*(r:ℝ)) := by
      apply (div_le_div_iff₀ tp (by positivity : 0 < 100*(r:ℝ))).mpr
      linarith only [tt,hle]
    exact lt_of_le_of_lt (add_le_add le_rfl small) cost
  have jp (p : ℕ) (hp : p ∈ J) : 0 < p := (Finset.mem_filter.mp hp).2.1.pos
  have discount := odd_prime_discount_cost hT (show T*T ≤ H from le_rfl) J jp
  have penalty : 1/((H:ℝ)+1) ≤ 1/(T:ℝ) := by
    apply one_div_le_one_div_of_le tp
    linarith only [show (T:ℝ) ≤ H by exact_mod_cast htH]
  have point (p : ℕ) (hp : p ∈ J) : max (1/(p:ℝ) - w r) 0 ≤
      max ((1 - 1/max (H:ℝ) (p:ℝ))/p - w r) 0 + 1/max (H:ℝ) (p:ℝ)/p := by
    apply max_le
    · rw [sub_div]
      linarith only [le_max_left (1/(p:ℝ) - 1/max (H:ℝ) (p:ℝ)/p - w r) 0]
    exact add_nonneg (le_max_right _ _) (by positivity)
  have delta := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib] at delta
  linarith only [slack,delta,discount,penalty,show (10:ℝ)/T = 1/T + 9/T by ring]
