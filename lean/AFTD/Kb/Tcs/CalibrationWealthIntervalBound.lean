import AFTD.Prelude

/-!
# calibration_wealth_interval_bound

Topic: online_algorithms   Node: f7b82206be32

Provenance: helper lemma. Helper for OP-3720, arXiv:2612.20611 Sections 3 and 6 and Appendix A. Rational local mixtures for controlling interval products, experiment 66913.

For any finite set s of indices with real errors x i of absolute value at most one and a real stake 0 < a ≤ 1/2, if the product of 1 + a x i over s is at most M, then the sum of the errors over s is at most log(M)/a + 2a times the cardinality of s.
-/

theorem calibration_wealth_interval_bound {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (hx : ∀ i ∈ s, |x i| ≤ 1) (a M : ℝ)
    (ha : 0 < a) (hs : a ≤ 1/2)
    (h : ∏ i ∈ s, (1 + a * x i) ≤ M) :
    ∑ i ∈ s, x i ≤ Real.log M / a + 2 * a * s.card := by
  have hp (i) (hi : i ∈ s) : 1 / 2 ≤ 1 + a * x i := by
    nlinarith [(abs_le.mp (hx i hi)).1]
  have pos (i) (hi : i ∈ s) : 0 < 1 + a * x i :=
    lt_of_lt_of_le (by norm_num) (hp i hi)
  have one (i) (hi : i ∈ s) : a * x i - 2*a^2 ≤ Real.log (1+a*x i) := by
    have t := Real.log_le_sub_one_of_pos (inv_pos.mpr (pos i hi))
    rw [Real.log_inv] at t
    have m : (1+a*x i)⁻¹ ≤ 1 - a*x i + 2*a^2 := by
      rw [inv_le_iff_one_le_mul₀ (pos i hi)]
      have v := mul_le_mul_of_nonneg_left (hp i hi) (sq_nonneg a)
      have u := mul_le_mul_of_nonneg_left
        (show (x i)^2 ≤ 1 by nlinarith [(abs_le.mp (hx i hi)).1,(abs_le.mp (hx i hi)).2])
        (sq_nonneg a)
      nlinarith
    linarith
  have l := Real.log_le_log (Finset.prod_pos pos) h
  rw [Real.log_prod (fun i hi => (pos i hi).ne')] at l
  have b := (Finset.sum_le_sum one).trans l
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at b
  rw [← sub_le_iff_le_add, le_div_iff₀ ha]
  linarith
