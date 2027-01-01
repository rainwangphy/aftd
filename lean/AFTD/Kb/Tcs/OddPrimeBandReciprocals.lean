import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeLogSumBound
import AFTD.Kb.Tcs.OddPrimeLogSumLower
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# odd_prime_band_reciprocals

Topic: graphs   Node: 3c1ede72b258

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

Suppose log(2n) ≥ 30000 and P is a finite set of primes with 2p² ≤ n and p⁵ ≥ (2n)². Then the sum of their reciprocals is at most 1/3.
-/

open Finset in
theorem odd_prime_band_reciprocals {n : ℕ} (hl : 30000 ≤ Real.log (2*(n:ℝ)))
    (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime ∧ 2*p*p ≤ n)
    (band : ∀ p ∈ P, (2*n)^2 ≤ p^5) :
    (∑ p ∈ P, 1/(p:ℝ)) ≤ 1/3 := by
  by_cases ne : P.Nonempty
  case neg =>
    rw [Finset.not_nonempty_iff_eq_empty.mp ne]
    norm_num
  let a := P.min' ne
  let b := P.max' ne
  let m := a - 1
  have ha : a ∈ P := P.min'_mem ne
  have hb : b ∈ P := P.max'_mem ne
  have pa := (pr a ha).1
  have pb := (pr b hb).1
  have ap : 0 < (a:ℝ) := by exact_mod_cast pa.pos
  have bp : 0 < (b:ℝ) := by exact_mod_cast pb.pos
  have low : ∀ p ∈ P, a ≤ p := fun _ h => P.min'_le _ h
  have high : ∀ p ∈ P, p ≤ b := fun _ h => P.le_max' _ h
  have mpos : 0 < m := by unfold m; have := pa.two_le; omega
  have mpos' : (0:ℝ) < m := by exact_mod_cast mpos
  have mz : Real.log a ≤ Real.log m + 1 := by
    have h := Real.log_le_log ap (show (a:ℝ) ≤ m*2 by
      exact_mod_cast (show a ≤ m*2 by unfold m; have := pa.two_le; omega))
    rw [Real.log_mul mpos'.ne' (by norm_num)] at h
    linarith only [h,Real.log_two_lt_d9]
  have nb := (pr b hb).2
  have hn : 0 < n := lt_of_lt_of_le (by have := pb.pos; positivity) nb
  let L := Real.log (2*(n:ℝ))
  have al : 2*L ≤ 5*Real.log a := by
    have t := Real.log_le_log (by positivity : 0 < (2*(n:ℝ))^2)
      (show (2*(n:ℝ))^2 ≤ (a:ℝ)^5 by exact_mod_cast band _ ha)
    rw [Real.log_pow,Real.log_pow] at t
    norm_num at t
    exact t
  have bl : 2*Real.log b ≤ L := by
    have u : b*b ≤ 2*n := by nlinarith only [nb,Nat.zero_le n]
    have t := Real.log_le_log (mul_pos bp bp) (show (b:ℝ)*b ≤ 2*n by exact_mod_cast u)
    rw [Real.log_mul bp.ne' bp.ne'] at t
    exact (two_mul _).trans_le t
  let f := fun p : ℕ => Real.log p / p
  have dj : Disjoint (Nat.primesLE m) P := by
    apply disjoint_left.mpr
    intro p hp h
    have le := (Nat.mem_primesLE.mp hp).1
    have := low p h
    unfold m at le
    omega
  have sub : Nat.primesLE m ∪ P ⊆ Nat.primesLE b := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨hm,pp⟩ := Nat.mem_primesLE.mp h
      exact Nat.mem_primesLE.mpr ⟨hm.trans ((Nat.sub_le _ _).trans (high _ ha)),pp⟩
    exact Nat.mem_primesLE.mpr ⟨high p h,(pr p h).1⟩
  have bd : (∑ p ∈ Nat.primesLE m, f p) + ∑ p ∈ P, f p ≤ Real.log b+2 := by
    rw [← sum_union dj]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))).trans (odd_prime_log_sum_bound pb.pos)
  have wt : Real.log a * (∑ p ∈ P, 1/(p:ℝ)) ≤ ∑ p ∈ P, f p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log ap (Nat.cast_le.mpr (low p hp))) (Nat.cast_nonneg _)
  have lo : 95/100*Real.log m-300 ≤ ∑ p ∈ Nat.primesLE m, f p := odd_prime_log_sum_lower mpos
  have pos := Real.log_pos (show 1 < (a:ℝ) by exact_mod_cast pa.one_lt)
  apply le_of_mul_le_mul_left _ pos
  change 30000 ≤ L at hl
  linarith only [hl,mz,al,bl,bd,wt,lo]
