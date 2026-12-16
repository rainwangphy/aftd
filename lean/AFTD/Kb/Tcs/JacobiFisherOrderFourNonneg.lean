import AFTD.Prelude
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.C

/-!
# jacobi_fisher_order_four_nonneg

Topic: combinatorics   Node: fa0e14cee843

Provenance: original. Related work: AFTD open problem OP-3727 (a question raised here, moving the angular tests of OP-3583 to two-parameter Jacobi weights); the 'if' direction at order p = 4.

Let 0 < a ≤ b be reals with 2a²+2ab+4a-b-1 ≥ 0. For k ≤ 4 and x in [0,1], the value at x of jacobi_fisher_iterate a b 4 k is nonnegative. jacobi_fisher_iterate a b p k is the real polynomial F_k defined as follows. F_0 = X^(p mod 2) * (shifted_jacobi_polynomial (p/2) b (a-1+(p mod 2)))^2 with p/2 the natural-number quotient, and F_{k+1} = X(1-X) F_k'' + (a-(a+b)X) F_k' + (p-k)(p-k+a+b-1) F_k, with p-k computed in the reals.
-/

namespace JacobiFisherQuartic
open Polynomial

theorem choose_two' (r : ℝ) : Ring.choose r 2 = r*(r-1)/2 := by
  have h : descPochhammer ℤ 2 = X^2 - X := by
    simp [descPochhammer_succ_right]; ring
  rw [Ring.choose_eq_smul, h]
  simp [Polynomial.smeval_sub, Polynomial.smeval_X_pow, Polynomial.smeval_X, Nat.factorial]
  ring

theorem jacobi_fisher_iterate_succ_quartic (a b : ℝ) (p k : ℕ) (c0 c1 c2 c3 c4 : ℝ)
    (h : jacobi_fisher_iterate a b p k = C c0 + C c1*X + C c2*X^2 + C c3*X^3 + C c4*X^4) :
    jacobi_fisher_iterate a b p (k+1) =
      C (a*c1 + ((p:ℝ)-k)*((p:ℝ)-k+a+b-1)*c0)
      + C (2*(1+a)*c2 + (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-(a+b))*c1)*X
      + C (3*(2+a)*c3 + (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-2*(1+a+b))*c2)*X^2
      + C (4*(3+a)*c4 + (((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-3*(2+a+b))*c3)*X^3
      + C ((((p:ℝ)-k)*((p:ℝ)-k+a+b-1)-4*(3+a+b))*c4)*X^4 := by
  rw [jacobi_fisher_iterate, h]
  apply Polynomial.funext
  intro x
  simp [derivative_mul, derivative_pow]
  ring

theorem four_zero (a b : ℝ) : jacobi_fisher_iterate a b 4 0 =
    C (a^2*(a+1)^2/4) + C (-a*(a+1)^2*(a+b+2))*X
      + C ((a+1)*(a+b+2)*(3*a^2+3*a*b+9*a+2*b+4)/2)*X^2
      + C (-(a+1)*(a+b+2)^2*(a+b+3))*X^3 + C ((a+b+2)^2*(a+b+3)^2/4)*X^4 := by
  apply Polynomial.funext
  intro x
  simp [jacobi_fisher_iterate, shifted_jacobi_polynomial, Finset.sum_range_succ,
    Ring.choose_one_right, Ring.choose_zero_right, choose_two']
  ring

theorem four_one (a b : ℝ) : jacobi_fisher_iterate a b 4 1 =
    C (a^2*(a+1)^2) + C (-(a+1)^2*(a+b+2)*(3*a-2*b-4))*X
      + C ((a+1)*(a+b+2)*(3*a^2-a*b+a-4*b^2-16*b-16))*X^2
      + C ((2*b+3-a)*(a+b+2)^2*(a+b+3))*X^3 + C 0*X^4 := by
  rw [jacobi_fisher_iterate_succ_quartic a b 4 0 _ _ _ _ _ (four_zero a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · exact congrArg C (by push_cast; ring)
  · exact congrArg (fun r => C r * X) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^2) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^3) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^4) (by push_cast; ring)

theorem four_two (a b : ℝ) : jacobi_fisher_iterate a b 4 2 =
    C (2*(b+2)*(a+b+2)*(a*(a+1)^2)) + C (-(2*(b+2)*(a+b+2)*(2*(a+1)^2*(a+b+1))))*X
      + C (2*(b+2)*(a+b+2)*(a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11))*X^2
      + C 0*X^3 + C 0*X^4 := by
  rw [jacobi_fisher_iterate_succ_quartic a b 4 1 _ _ _ _ _ (four_one a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · exact congrArg C (by push_cast; ring)
  · exact congrArg (fun r => C r * X) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^2) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^3) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^4) (by push_cast; ring)

theorem four_three (a b : ℝ) : jacobi_fisher_iterate a b 4 3 =
    C 0 + C (12*(a+1)*(b+1)*(b+2)*(a+b+2)*(a+b+3))*X + C 0*X^2 + C 0*X^3 + C 0*X^4 := by
  rw [jacobi_fisher_iterate_succ_quartic a b 4 2 _ _ _ _ _ (four_two a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · exact congrArg C (by push_cast; ring)
  · exact congrArg (fun r => C r * X) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^2) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^3) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^4) (by push_cast; ring)

theorem four_four (a b : ℝ) : jacobi_fisher_iterate a b 4 4 =
    C (12*a*(a+1)*(b+1)*(b+2)*(a+b+2)*(a+b+3)) + C 0*X + C 0*X^2 + C 0*X^3 + C 0*X^4 := by
  rw [jacobi_fisher_iterate_succ_quartic a b 4 3 _ _ _ _ _ (four_three a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · exact congrArg C (by push_cast; ring)
  · exact congrArg (fun r => C r * X) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^2) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^3) (by push_cast; ring)
  · exact congrArg (fun r => C r * X^4) (by push_cast; ring)

theorem quad_nonneg (A B K : ℝ) (hA : 0 < A) (hD : 0 ≤ 4*A*K-B^2) (x : ℝ) :
    0 ≤ A*x^2 - B*x + K := by
  refine nonneg_of_mul_nonneg_right ?_ (mul_pos (by norm_num : (0:ℝ) < 4) hA)
  have : 4*A*(A*x^2 - B*x + K) = (2*A*x-B)^2 + (4*A*K-B^2) := by ring
  rw [this]
  positivity

theorem order_four_discriminant (a b : ℝ) (ha : 1/4 ≤ a) (hab : a ≤ b) :
    0 ≤ 128*a^5*b + 112*a^5 + 384*a^4*b^2 + 1344*a^4*b + 945*a^4 + 384*a^3*b^3 + 2736*a^3*b^2 + 5685*a^3*b + 3435*a^3 + 128*a^2*b^4 + 1888*a^2*b^3 + 7608*a^2*b^2 + 11649*a^2*b + 5922*a^2 + 384*a*b^4 + 2868*a*b^3 + 7728*a*b^2 + 8784*a*b + 3456*a - 108*b^3 - 648*b^2 - 1296*b - 864 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ a = t+1/4 := ⟨a-1/4, by linarith, by ring⟩
  obtain ⟨c, hc0, rfl⟩ : ∃ c, 0 ≤ c ∧ b = t+1/4+c := ⟨b-(t+1/4), by linarith, by ring⟩
  ring_nf
  positivity

theorem order_four_remainder (a b x : ℝ) (ha : 1/4 ≤ a) (hab : a ≤ b) :
    0 ≤ (4*a+4*b+9)*(a+b+2)*(4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b)*x^2
      - (a+1)*(a+b+2)*(32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36)*x + (4*a+4*b+9)^2*a^2*(a+1) := by
  have ha0 : 0 < a := by linarith
  have hb : 0 < b := by linarith
  refine quad_nonneg _ _ _ (by positivity) ?_ x
  have core : 4*(4*a+4*b+9)^3*(4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b)*a^2 - (a+1)*(a+b+2)*(32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36)^2 = 3*(128*a^5*b + 112*a^5 + 384*a^4*b^2 + 1344*a^4*b + 945*a^4 + 384*a^3*b^3 + 2736*a^3*b^2 + 5685*a^3*b + 3435*a^3 + 128*a^2*b^4 + 1888*a^2*b^3 + 7608*a^2*b^2 + 11649*a^2*b + 5922*a^2 + 384*a*b^4 + 2868*a*b^3 + 7728*a*b^2 + 8784*a*b + 3456*a - 108*b^3 - 648*b^2 - 1296*b - 864) := by ring
  have hD := order_four_discriminant a b ha hab
  have : 4*((4*a+4*b+9)*(a+b+2)*(4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b))*((4*a+4*b+9)^2*a^2*(a+1))
      - ((a+1)*(a+b+2)*(32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36))^2 =
      (a+1)*(a+b+2)*(4*(4*a+4*b+9)^3*(4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b)*a^2 - (a+1)*(a+b+2)*(32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36)^2) := by
    generalize (4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b) = A
    generalize (32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36) = B
    ring
  rw [this, core]
  positivity

theorem order_four_split (a b x : ℝ) :
    (4*a+4*b+9)^2*((2*b+3-a)*(a+b+2)^2*(a+b+3)*x^3
      + (a+1)*(a+b+2)*(3*a^2-a*b+a-4*b^2-16*b-16)*x^2
      - (a+1)^2*(a+b+2)*(3*a-2*b-4)*x + a^2*(a+1)^2) =
    (2*b+3-a)*(a+b+2)^2*(a+b+3)*x*((4*a+4*b+9)*x-4*(a+1))^2
    + (a+1)*((4*a+4*b+9)*(a+b+2)*(4*a^3+8*a^2*b+15*a^2+4*a*b^2+19*a*b+17*a+4*b^2+8*b)*x^2
      - (a+1)*(a+b+2)*(32*a^3+64*a^2*b+120*a^2+32*a*b^2+120*a*b+99*a-18*b-36)*x + (4*a+4*b+9)^2*a^2*(a+1)) := by
  ring

end JacobiFisherQuartic

theorem jacobi_fisher_order_four_nonneg (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hc : 0 ≤ 2*a^2+2*a*b+4*a-b-1) :
    ∀ k ≤ 4, ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ (jacobi_fisher_iterate a b 4 k).eval x := open Polynomial in by
  have ha4 : 1/4 ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (show 0 ≤ 1-2*a by linarith)]
  have hb : 0 < b := ha.trans_le hab
  have e0 (x : ℝ) : (jacobi_fisher_iterate a b 4 0).eval x =
      x^0*(((a+b+2)*(a+b+3)*x^2 - 2*(a+1)*(a+b+2)*x + a*(a+1))/2)^2 := by
    rw [JacobiFisherQuartic.four_zero]; simp; ring
  have e1 (x : ℝ) : (jacobi_fisher_iterate a b 4 1).eval x =
      (2*b+3-a)*(a+b+2)^2*(a+b+3)*x^3
      + (a+1)*(a+b+2)*(3*a^2-a*b+a-4*b^2-16*b-16)*x^2
      - (a+1)^2*(a+b+2)*(3*a-2*b-4)*x + a^2*(a+1)^2 := by
    rw [JacobiFisherQuartic.four_one]; simp; ring
  have e2 (x : ℝ) : (jacobi_fisher_iterate a b 4 2).eval x =
      2*(b+2)*(a+b+2)*((a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11)*x^2
        - 2*(a+1)^2*(a+b+1)*x + a*(a+1)^2) := by
    rw [JacobiFisherQuartic.four_two]; simp; ring
  have e3 (x : ℝ) : (jacobi_fisher_iterate a b 4 3).eval x =
      12*(a+1)*(b+1)*(b+2)*(a+b+2)*(a+b+3)*x := by
    rw [JacobiFisherQuartic.four_three]; simp; try ring
  have e4 (x : ℝ) : (jacobi_fisher_iterate a b 4 4).eval x =
      12*a*(a+1)*(b+1)*(b+2)*(a+b+2)*(a+b+3) := by
    rw [JacobiFisherQuartic.four_four]; simp; try ring
  intro k hk x hx
  obtain ⟨hx0, hx1⟩ := hx
  interval_cases k
  · rw [e0]; positivity
  · -- one completed square times x, then a quadratic with nonpositive discriminant
    rw [e1]
    have hq := JacobiFisherQuartic.order_four_remainder a b x ha4 hab
    have h3 : 0 ≤ 2*b+3-a := by linarith
    refine nonneg_of_mul_nonneg_right ?_ (show (0:ℝ) < (4*a+4*b+9)^2 by positivity)
    rw [JacobiFisherQuartic.order_four_split]
    positivity
  · rw [e2]
    have hA : 0 < a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11 := by positivity
    have hq : 0 ≤ (a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11)*x^2
        - 2*(a+1)^2*(a+b+1)*x + a*(a+1)^2 := by
      refine nonneg_of_mul_nonneg_right ?_ hA
      have : (a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11) *
          ((a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11)*x^2
            - 2*(a+1)^2*(a+b+1)*x + a*(a+1)^2) =
          ((a^3+2*a^2*b+4*a^2+a*b^2+8*a*b+8*a+4*b^2+15*b+11)*x - (a+1)^2*(a+b+1))^2
          + (a+1)^2*((b+1)*((2*a^2+2*a*b+4*a-b-1)+3*a)) := by ring
      rw [this]
      positivity
    positivity
  · rw [e3]; positivity
  · rw [e4]; positivity
