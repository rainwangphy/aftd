import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeLogSumBound
import AFTD.Kb.Tcs.OddPrimeLogWeightBound

/-!
# odd_prime_reserve_margin

Topic: graphs   Node: 3fb85c42396e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let r be an odd prime with r² < 2n and put w(t) = t^(log(2)/log(2n) − 1). Suppose C bounds w(r) from above and bounds 1/p for each prime p < r with 2p² > n. If (17/20)(log r + 2)/log(2n) plus C times the number of primes below r plus E is below 1/2, the sum of w over odd primes below r plus E is less than the sum over primes p with 2p² ≤ n of the positive parts of 1/p − w(r).
-/

theorem odd_prime_reserve_margin {n r : ℕ} {C E : ℝ}
    (hr : r.Prime) (ho : 2 < r) (hs : r*r < 2*n)
    (cost : (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1) ≤ C)
    (loss : ∀ p ∈ (Nat.primesLE r).erase r, n < 2*p*p → 1/(p:ℝ) ≤ C)
    (space : (17/20)*(Real.log r + 2)/Real.log (2*n) +
      (((Nat.primesLE r).erase r).card:ℝ)*C + E < 1/2) :
      let S := (Finset.range (2*n)).filter fun r => r.Prime ∧ 2 < r ∧ r*r < 2*n
      let J := (Finset.range (2*n)).filter fun p => p.Prime ∧ 2*p*p ≤ n
      let w := fun r : ℕ => (r:ℝ) ^ (Real.log 2 / Real.log (2*n) - 1)
      (∑ t ∈ S.filter (fun t => t < r), w t) + E <
        ∑ p ∈ J, max (1 / (p:ℝ) - w r) 0 := by
  classical
  intro S J w
  let U := (Nat.primesLE r).erase r
  let T := S.filter (fun t => t < r)
  let L := Real.log (2*(n:ℝ))
  have rn : r < 2*n := (Nat.le_mul_of_pos_right _ hr.pos).trans_lt hs
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < 2*n by omega))
  have U2 : 2 ∈ U :=
    Finset.mem_erase.mpr ⟨ho.ne,Nat.mem_primesLE.mpr ⟨ho.le,Nat.prime_two⟩⟩
  have sub : T ⊆ U.erase 2 := by
    intro t ht
    obtain ⟨ht,htr⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,pt,hot,_⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_erase.mpr ⟨hot.ne',Finset.mem_erase.mpr ⟨htr.ne,
      Nat.mem_primesLE.mpr ⟨htr.le,pt⟩⟩⟩
  have sum1 : (∑ t ∈ T, 1 / (t:ℝ)) + 1/2 ≤ ∑ p ∈ U, 1 / (p:ℝ) := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun t : ℕ => 1/(t:ℝ))
      sub (fun _ _ _ => by positivity)
    have e := Finset.sum_erase_add _ (fun t : ℕ => 1/(t:ℝ)) U2
    push_cast at e
    linarith only [h,e]
  have logs : (∑ t ∈ T, Real.log t / t) ≤ Real.log r + 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (odd_prime_log_sum_bound hr.pos)
    · intro t ht
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (sub ht)).2).2
    exact fun t _ _ => div_nonneg (Real.log_natCast_nonneg t) (by positivity)
  have total : (∑ t ∈ T, w t) ≤ (∑ t ∈ T, 1 / (t:ℝ)) +
      (17/20)*(Real.log r+2)/L := by
    calc
      _ ≤ ∑ t ∈ T, (1 / (t:ℝ) + (17/20)*(Real.log t / t)/L) := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨_,_,hot,htn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp ht).1
        exact (odd_prime_log_weight_bound hot.le htn).1
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left logs (by norm_num)) hL.le)
  let b (p : ℕ) := max (1/(p:ℝ)-w r) 0
  have avail : (∑ p ∈ U, 1 / (p:ℝ)) ≤ (∑ p ∈ J, b p) + U.card*C := by
    have h : (∑ p ∈ U, 1/(p:ℝ)) ≤ ∑ p ∈ U, ((if p ∈ J then b p else 0) + C) := by
      apply Finset.sum_le_sum
      intro p hpu
      split
      · have hc : w r ≤ C := cost
        exact sub_le_iff_le_add.mp
          (le_trans (sub_le_sub_left hc _) (le_max_left _ _))
      next h =>
        rw [zero_add]
        apply loss p hpu
        by_contra! hv
        obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp hpu).2
        exact h (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle.trans_lt rn),hpr,hv⟩)
    rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
    exact h.trans (add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ ht => (Finset.mem_filter.mp ht).2) (fun _ _ _ => le_max_right _ _)) le_rfl)
  change (∑ t ∈ T, w t) + E < ∑ p ∈ J, b p
  change (17/20)*(Real.log r+2)/L + (U.card:ℝ)*C + E < 1/2 at space
  linarith only [sum1,total,avail,space]
