import AFTD.Prelude

/-!
# odd_prime_log_sum_bound

Topic: graphs   Node: 98469b92b93e

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Estimates to fit prime groups into input capacities.

For each positive integer m, the sum of log(p)/p over primes p ≤ m is at most log(m)+2.
-/

open Finset in
theorem odd_prime_log_sum_bound {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / p) ≤ Real.log m + 2 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  -- Each integer contributes the logarithm of the product of its distinct prime factors.
  have hrow (k : ℕ) (hk : k ∈ range m) :
      (∑ p ∈ Nat.primesLE m, if p ∣ k + 1 then Real.log (p : ℝ) else 0) ≤
        Real.log m := by
    have hkm : k + 1 ≤ m := mem_range.mp hk
    have hfac : (Nat.primesLE m).filter (fun p => p ∣ k + 1) = (k + 1).primeFactors := by
      ext p
      rw [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors_of_ne_zero (Nat.succ_ne_zero k)]
      exact ⟨fun h => ⟨h.1.2, h.2⟩,
        fun h => ⟨⟨(Nat.le_of_dvd (Nat.succ_pos k) h.2).trans hkm, h.1⟩, h.2⟩⟩
    have hd := Nat.prod_primeFactors_dvd (k + 1)
    have hpos := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos k)
    have hle := (Nat.le_of_dvd (Nat.succ_pos k) hd).trans hkm
    have hlog : Real.log ((∏ p ∈ (k + 1).primeFactors, p : ℕ) : ℝ) ≤ Real.log m :=
      Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hle)
    have hnz (p : ℕ) (hp : p ∈ (k + 1).primeFactors) : (p : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
    rw [Nat.cast_prod, Real.log_prod hnz] at hlog
    rw [← sum_filter (fun p => p ∣ k + 1) (fun p => Real.log (p : ℝ)), hfac]
    exact hlog
  have hcount :
      (∑ p ∈ Nat.primesLE m, ((m / p : ℕ) : ℝ) * Real.log p) ≤
        (m : ℝ) * Real.log m := by
    calc
      _ = ∑ p ∈ Nat.primesLE m, ∑ k ∈ range m,
          if p ∣ k + 1 then Real.log (p : ℝ) else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter (fun k => p ∣ k + 1) (fun _ => Real.log (p : ℝ)),
          sum_const, Nat.card_multiples, nsmul_eq_mul]
      _ ≤ ∑ _k ∈ range m, Real.log m := by
        rw [sum_comm]
        exact sum_le_sum hrow
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  -- Rounding m / p down costs at most one copy of log p.
  have herror : (∑ p ∈ Nat.primesLE m, Real.log (p : ℝ)) ≤ 2 * (m : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    refine (Chebyshev.theta_le_log4_mul_x hm'.le).trans (mul_le_mul_of_nonneg_right ?_ hm'.le)
    rw [Real.log_four_eq]
    linarith only [Real.log_two_lt_d9]
  refine le_of_mul_le_mul_right ?_ hm'
  rw [sum_mul]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE m, (((m / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
      refine sum_le_sum fun p hp => ?_
      have hpr := Nat.prime_of_mem_primesLE hp
      have hp' : 0 < (p : ℝ) := by exact_mod_cast hpr.pos
      have hq : (m : ℝ) / p ≤ ((m / p : ℕ) : ℝ) + 1 := by
        apply (div_le_iff₀ hp').mpr
        rw [mul_comm]
        exact_mod_cast (Nat.lt_mul_div_succ m hpr.pos).le
      have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc
        _ = ((m : ℝ) / p) * Real.log p := by ring
        _ ≤ (((m / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right hq hl
        _ = _ := by ring
    _ ≤ (m : ℝ) * Real.log m + 2 * (m : ℝ) := by
      rw [sum_add_distrib]
      exact add_le_add hcount herror
    _ = _ := by ring
