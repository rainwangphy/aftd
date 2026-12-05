import AFTD.Prelude

/-!
# short_star_covariance_factor_bound

Topic: linear algebra   Node: f0961b133232

Provenance: helper lemma. Scalar covariance factor for the fixed-type short-star route to arXiv:2612.00371v1, Conjecture 8.2.

For 0<q<2/3 and 0≤s≤1, the scalar covariance factor (1+q s²)²−(1+q/2)²s² is positive and at most one.
-/

theorem short_star_covariance_factor_bound (q s : ℝ)
    (hq0 : 0 < q) (hq2 : 3*q < 2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < (1 + q*s^2)^2 - (1 + q/2)^2*s^2 ∧
      (1 + q*s^2)^2 - (1 + q/2)^2*s^2 ≤ 1 := by
  have hs2 : s^2 ≤ 1 := pow_le_one₀ hs0 hs1
  have hcoef : 0 < 1 - 3*q/2 := by linarith
  have hlin : 0 < 1 + q*s^2 - (1+q/2)*s := by
    have hprod : 0 ≤ (1-s)*(1-3*q/2) := mul_nonneg (by linarith) hcoef.le
    have hsq : 0 ≤ q*(s-1)^2 := by positivity
    nlinarith
  have hplus : 0 < 1 + q*s^2 + (1+q/2)*s := by positivity
  constructor
  · have h := mul_pos hlin hplus
    nlinarith
  · have hgap : 0 ≤ (1-3*q/2)*(1+q/2) := mul_nonneg hcoef.le (by positivity)
    have hmul : 0 ≤ q^2*(1-s^2) := mul_nonneg (sq_nonneg q) (by linarith)
    have hs : 0 ≤ s^2 := sq_nonneg s
    have hbig : 0 ≤ s^2*((1+q/2)^2 - 2*q - q^2*s^2) := by
      have hh : 0 ≤ (1+q/2)^2 - 2*q - q^2*s^2 := by nlinarith [hgap, hmul]
      exact mul_nonneg hs hh
    nlinarith
