import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate

/-!
# jacobi_fisher_order_two_nonneg

Topic: combinatorics   Node: aa12789bcc89

Provenance: helper lemma. AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); its order p = 2.

Let a, b be positive reals. For k ≤ 2 and x in [0,1], the value at x of jacobi_fisher_iterate a b 2 k is nonnegative. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

namespace JacobiFisherOrderTwo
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

end JacobiFisherOrderTwo

theorem jacobi_fisher_order_two_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ k ≤ 2, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b 2 k).eval x := open Polynomial in by
  have h0 := JacobiFisherOrderTwo.zero_two a b
  have h1 := JacobiFisherOrderTwo.it_succ a b 2 0 _ _ _ _ h0
  have h2 := JacobiFisherOrderTwo.it_succ a b 2 1 _ _ _ _ h1
  intro k hk x hx
  obtain ⟨hx0, hx1⟩ := hx
  interval_cases k
  · have : (jacobi_fisher_iterate a b 2 0).eval x = ((a+b+1)*x-a)^2 := by
      rw [h0]; simp; ring
    rw [this]; positivity
  · have : (jacobi_fisher_iterate a b 2 1).eval x = 2*(b+1)*(a+b+1)*x - 0 := by
      rw [h1]; simp; ring
    rw [this]; simp; positivity
  · have : (jacobi_fisher_iterate a b 2 2).eval x = 2*(b+1)*(a+b+1)*a := by
      rw [h2]; simp; ring
    rw [this]; positivity
