import AFTD.Prelude

/-!
# odd_prime_log_sum_lower

Topic: graphs   Node: 34bc04a77add

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Comparison of sifted counts for unions of singleton target demands.

For every positive integer m the sum of log p / p over primes p ≤ m is at least 0.95 log m − 300.
-/

open Finset in
theorem odd_prime_log_sum_lower {m : ℕ} (hm : 0 < m) :
    (95:ℝ)/100 * Real.log m - 300 ≤ ∑ p ∈ Nat.primesLE m, Real.log (p : ℝ) / p := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have eq : m.factorial.primeFactors = Nat.primesLE m := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero m), Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2, h.1⟩, fun h => ⟨h.2, h.2.dvd_factorial.mpr h.1⟩⟩
  let v := fun p : ℕ => (m.factorial.factorization p : ℝ)
  have form : Real.log m.factorial = ∑ p ∈ Nat.primesLE m, v p * Real.log p := by
    simpa only [Finsupp.sum, Nat.support_factorization, eq, v] using
      Real.log_nat_eq_sum_factorization m.factorial
  have term (p : ℕ) (hp : p ∈ Nat.primesLE m) :
      (95:ℝ)/100 * (v p * Real.log p) ≤
        m * (Real.log p / p + if p < 20 then (1:ℝ) else 0) := by
    have pr := Nat.prime_of_mem_primesLE hp
    have pp : (0:ℝ) < p := by exact_mod_cast pr.pos
    have lv := Real.log_natCast_nonneg p
    have nv : 0 ≤ v p := by unfold v; positivity
    have hv : ((p:ℝ)-1) * v p ≤ m := by
      have z : (p-1) * m.factorial.factorization p ≤ m :=
        (Nat.sub_one_mul_factorization_factorial pr).trans_le (Nat.sub_le _ _)
      have zz : ((p-1 : ℕ) : ℝ) * v p ≤ m := by
        unfold v
        exact_mod_cast z
      rwa [Nat.cast_sub pr.one_le, Nat.cast_one] at zz
    by_cases h : p < 20
    · rw [if_pos h]
      have hv' := (mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos pp) nv).trans hv
      have hn := mul_nonneg hm'.le (div_nonneg lv pp.le)
      linarith only [hv', hn, hm']
    rw [if_neg h, add_zero]
    have big : (20:ℝ) ≤ p := by exact_mod_cast le_of_not_gt h
    have hv' : (95:ℝ)/100 * v p ≤ (m:ℝ)/p := by
      apply (le_div_iff₀ pp).mpr
      have hq : (95:ℝ)/100 * p ≤ p-1 := by linarith only [big]
      linarith only [mul_le_mul_of_nonneg_right hq nv, hv]
    calc
      _ = (95:ℝ)/100 * v p * Real.log p := (mul_assoc _ _ _).symm
      _ ≤ (m:ℝ)/p * Real.log p := mul_le_mul_of_nonneg_right hv' lv
      _ = _ := by ring
  have cost := sum_le_sum term
  rw [← mul_sum, ← form, ← mul_sum, sum_add_distrib, sum_boole] at cost
  have small : ((Nat.primesLE m).filter (fun p => p < 20)).card ≤ 20 := by
    have hi : ((Nat.primesLE m).filter (fun p => p < 20)) ⊆ range 20 :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    exact (card_le_card hi).trans_eq (card_range 20)
  have small' : (((Nat.primesLE m).filter (fun p => p < 20)).card:ℝ) ≤ 20 := by
    exact_mod_cast small
  have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith only [Real.pi_gt_three])
  have fac := Stirling.le_log_factorial_stirling hm.ne'
  refine le_of_mul_le_mul_left ?_ hm'
  linarith only [hpi, fac, Real.log_natCast_nonneg m, cost, mul_le_mul_of_nonneg_left small' hm'.le, hm']
