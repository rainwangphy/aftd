import AFTD.Prelude

/-!
# exceptional_grouped_ode_forces_zero

Topic: algebra   Node: 6488cf372167

Provenance: helper lemma. Polynomial inversion for a grouped-tree stress family related to arXiv:2612.02091v1, Conjecture 4.4.

A rational polynomial satisfying the displayed first-order polynomial differential equation is zero.
-/

open Polynomial in
theorem exceptional_grouped_ode_forces_zero (H : ℚ[X])
    (h : (2 - 3*X - 4*X^2 - 3*X^3) * H.derivative + X*(2-3*X)*H = 0) : H = 0 := by
  by_contra hn
  let n := H.natDegree
  have hnlead : H.coeff n ≠ 0 := by
    change H.leadingCoeff ≠ 0
    exact Polynomial.leadingCoeff_ne_zero.mpr hn
  have hhigh (k : ℕ) (hk : n < k) : H.coeff k = 0 := by
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simpa [n] using hk
  have hc := congrArg (fun p : ℚ[X] => p.coeff (n+2)) h
  have expand : (2 - 3*X - 4*X^2 - 3*X^3) * H.derivative + X*(2-3*X)*H =
      C 2*H.derivative - C 3*(X^1*H.derivative) - C 4*(X^2*H.derivative) -
        C 3*(X^3*H.derivative) + C 2*(X^1*H) - C 3*(X^2*H) := by
    simp only [map_ofNat]
    ring
  rw [expand] at hc
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative, coeff_zero] at hc
  by_cases n0 : n = 0
  · have hcst : H = C (H.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by simpa [n] using n0)
    rw [hcst] at h
    simp only [derivative_C, mul_zero, zero_add] at h
    have hfac : (X * (2-3*X) : ℚ[X]) ≠ 0 := by
      apply mul_ne_zero X_ne_zero
      intro hz
      have hc0 := congrArg (fun p : ℚ[X] => p.coeff 0) hz
      norm_num at hc0
    have hc0 : C (H.coeff 0) = 0 := (mul_eq_zero.mp h).resolve_left hfac
    exact hn (hcst.trans hc0)
  · have hn1 : 1 ≤ n := by omega
    have h3 : 3 ≤ n+2 := by omega
    have idx : n+2-3+1=n := by omega
    simp only [show 1 ≤ n+2 by omega, show 2 ≤ n+2 by omega, h3, ite_true] at hc
    have h1 : n+2-1+1=n+2 := by omega
    have h2 : n+2-2+1=n+1 := by omega
    have h4 : n+2-1=n+1 := by omega
    have h5 : n+2-2=n := by omega
    rw [h1,h2,idx,h4,h5] at hc
    simp only [hhigh (n+1) (by omega), hhigh (n+2) (by omega), hhigh (n+3) (by omega), zero_mul, mul_zero, sub_zero, zero_add] at hc
    have hnpos : (0 : ℚ) < (n : ℚ) + 1 := by positivity
    have : H.coeff n = 0 := by nlinarith
    exact hnlead this
