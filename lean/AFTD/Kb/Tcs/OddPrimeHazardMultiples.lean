import AFTD.Prelude
import AFTD.Kb.Tcs.OddPrimeCofactorSpan

/-!
# odd_prime_hazard_multiples

Topic: graphs   Node: 6345a7593ddc

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

For real R ≥ 0 and a positive integer t, any finite set of odd natural multiples y of t with y ≤ R has sum of 2/(R+y) at most 1/t.
-/

theorem odd_prime_hazard_multiples {R : ℝ} (hR : 0 ≤ R) {t : ℕ} (ht : 0 < t)
    (Y : Finset ℕ) (hY : ∀ y ∈ Y, Odd y ∧ t ∣ y ∧ (y:ℝ) ≤ R) :
    (∑ y ∈ Y, 2 / (R + y)) ≤ 1 / (t:ℝ) := by
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  have lo (y : ℕ) (hy : y ∈ Y) : (t:ℝ) ≤ y := by
    have := Nat.odd_iff.mp (hY y hy).1
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < y) (hY y hy).2.1
  have count := odd_prime_cofactor_span Y hY (t:ℝ) (by linarith) lo
  calc
    _ ≤ ∑ _y ∈ Y, 2 / (R + t) := by
      refine Finset.sum_le_sum fun y hy => ?_
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith only [lo y hy]
    _ ≤ 1 / (t:ℝ) := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact (div_le_div_iff₀ (by positivity) pt).mpr (by linarith only [count])
