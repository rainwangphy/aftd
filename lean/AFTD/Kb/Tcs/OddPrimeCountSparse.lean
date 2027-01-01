import AFTD.Prelude

/-!
# odd_prime_count_sparse

Topic: graphs   Node: 5ab6189fa3a6

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Estimates to fit prime groups into input capacities.

There is a natural R such that for all naturals r ≥ R, one hundred times the number of primes up to and including r is at most r.
-/

open Filter in
theorem odd_prime_count_sparse :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r → 100 * (Nat.primesLE r).card ≤ r := by
  have hcast : Tendsto (fun r : ℕ => (r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun r : ℕ => Real.log (r : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hcast
  have hs : ∀ᶠ r : ℕ in atTop, 100 * (Nat.primesLE r).card ≤ r := by
    filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le
      (ε := 1) (by norm_num)), hlog.eventually (eventually_gt_atTop 0),
      hlog.eventually (eventually_ge_atTop (100 * (Real.log 4 + 1)))] with r hc hpos hl
    have hu : (Nat.primeCounting r : ℝ) ≤
        (Real.log 4 + 1) * (r : ℝ) / Real.log (r : ℝ) := by
      simpa only [Nat.floor_natCast] using hc
    have hb : (100 : ℝ) * Nat.primeCounting r ≤ (r : ℝ) := by
      calc
        _ ≤ 100 * ((Real.log 4 + 1) * (r : ℝ) / Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hu (by norm_num)
        _ ≤ (r : ℝ) := by
          rw [← mul_div_assoc, div_le_iff₀ hpos, ← mul_assoc]
          exact (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg r)).trans_eq
            (mul_comm _ _)
    rw [Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast hb
  exact eventually_atTop.1 hs
