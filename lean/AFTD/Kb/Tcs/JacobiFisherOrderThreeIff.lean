import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate

/-!
# jacobi_fisher_order_three_iff

Topic: combinatorics   Node: 782d4286330f

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); its order p = 3.

Let a, b be positive reals. The four polynomials jacobi_fisher_iterate a b 3 k with k ≤ 3 are all nonnegative at every x in [0,1] if and only if 2a²+2ab+4a-b-1 ≥ 0. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

namespace JacobiFisherCubic
open Polynomial

theorem step_cubic (a b q c0 c1 c2 c3 : ℝ) (F : ℝ[X])
    (hF : F = C c0 + C c1*X + C c2*X^2 + C c3*X^3) :
    X*(1-X)*derivative (derivative F) + (C a - C (a+b)*X)*derivative F + C (q*(q+a+b-1))*F
    = C (a*c1 + q*(q+a+b-1)*c0) + C (2*(1+a)*c2 + (q*(q+a+b-1)-(a+b))*c1)*X
      + C (3*(2+a)*c3 + (q*(q+a+b-1)-2*(1+a+b))*c2)*X^2
      + C ((q*(q+a+b-1)-3*(2+a+b))*c3)*X^3 := by
  subst hF
  apply Polynomial.funext
  intro x
  simp [derivative_mul, derivative_pow]
  ring

theorem zero_two (a b : ℝ) : jacobi_fisher_iterate a b 2 0 =
    C (a^2) + C (-2*a*(a+b+1))*X + C ((a+b+1)^2)*X^2 + C 0*X^3 := by
  apply Polynomial.funext
  intro x
  simp [jacobi_fisher_iterate, shifted_jacobi_polynomial, Finset.sum_range_succ,
    Ring.choose_one_right, Ring.choose_zero_right]
  ring

theorem zero_three (a b : ℝ) : jacobi_fisher_iterate a b 3 0 =
    C 0 + C ((a+1)^2)*X + C (-2*(a+1)*(a+b+2))*X^2 + C ((a+b+2)^2)*X^3 := by
  apply Polynomial.funext
  intro x
  simp [jacobi_fisher_iterate, shifted_jacobi_polynomial, Finset.sum_range_succ,
    Ring.choose_one_right, Ring.choose_zero_right]
  ring

theorem it_succ (a b : ℝ) (p k : ℕ) (c0 c1 c2 c3 : ℝ)
    (h : jacobi_fisher_iterate a b p k = C c0 + C c1*X + C c2*X^2 + C c3*X^3) :
    jacobi_fisher_iterate a b p (k+1) =
      C (a*c1 + ((p:ℝ)-k)*((p:ℝ)-k+a+b-1)*c0)
      + C (2*(1+a)*c2 + (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-(a+b))*c1)*X
      + C (3*(2+a)*c3 + (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-2*(1+a+b))*c2)*X^2
      + C ((((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-3*(2+a+b))*c3)*X^3 :=
  step_cubic a b ((p:ℝ)-k) c0 c1 c2 c3 _ h

end JacobiFisherCubic

theorem jacobi_fisher_order_three_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ k ≤ 3, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b 3 k).eval x) ↔
      0 ≤ 2*a^2+2*a*b+4*a-b-1 := open Polynomial in by
  have h0 := JacobiFisherCubic.zero_three a b
  have h1 := JacobiFisherCubic.it_succ a b 3 0 _ _ _ _ h0
  have h2 := JacobiFisherCubic.it_succ a b 3 1 _ _ _ _ h1
  have h3 := JacobiFisherCubic.it_succ a b 3 2 _ _ _ _ h2
  have e0 (x : ℝ) : (jacobi_fisher_iterate a b 3 0).eval x = x*((a+b+2)*x-(a+1))^2 := by
    rw [h0]; simp; ring
  have e1 (x : ℝ) : (jacobi_fisher_iterate a b 3 1).eval x =
      (a+b+2)*(a^2+a*b+2*a+4*b+4)*x^2 - 2*(a+1)^2*(a+b+1)*x + a*(a+1)^2 := by
      rw [h1]; simp; ring
  have e2 (x : ℝ) : (jacobi_fisher_iterate a b 3 2).eval x =
      6*(a+1)*(b+1)*(a+b+2)*x := by
      rw [h2]; simp; ring
  have e3 (x : ℝ) : (jacobi_fisher_iterate a b 3 3).eval x =
      6*(a+1)*(b+1)*(a+b+2)*a := by
      rw [h3]; simp; ring
  have hA : 0 < (a+b+2)*(a^2+a*b+2*a+4*b+4) := by positivity
  have key (x : ℝ) : ((a+b+2)*(a^2+a*b+2*a+4*b+4)) * (jacobi_fisher_iterate a b 3 1).eval x =
      ((a+b+2)*(a^2+a*b+2*a+4*b+4)*x - (a+1)^2*(a+b+1))^2
        + (a+1)^2*(b+1)*(2*a^2+2*a*b+4*a-b-1) := by
    rw [e1]; ring
  constructor
  · intro h
    have hv := h 1 (by norm_num) ((a+1)^2*(a+b+1)/((a+b+2)*(a^2+a*b+2*a+4*b+4)))
      ⟨by positivity, by rw [div_le_one hA]; nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hb, mul_pos (mul_pos ha ha) hb, sq_nonneg b, sq_nonneg a]⟩
    have hk := key ((a+1)^2*(a+b+1)/((a+b+2)*(a^2+a*b+2*a+4*b+4)))
    rw [mul_div_cancel₀ _ hA.ne', sub_self] at hk
    have : 0 ≤ (a+1)^2*(b+1)*(2*a^2+2*a*b+4*a-b-1) := by
      have := mul_nonneg hA.le hv
      rw [hk] at this; linarith
    exact nonneg_of_mul_nonneg_right this (by positivity)
  · intro hc k hk x hx
    obtain ⟨hx0, hx1⟩ := hx
    interval_cases k
    · rw [e0]; positivity
    · have := key x
      refine nonneg_of_mul_nonneg_right ?_ hA
      rw [this]; positivity
    · rw [e2]; positivity
    · rw [e3]; positivity
