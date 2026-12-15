import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_circle_modes

Topic: combinatorics   Node: aaa4482719aa

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

There are functions of the inner product equal on the circle to all integer cosine modes, with angular eigenvalues j². Up to degree p they expand in powers of one minus the inner product through p.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_circle_modes (p : ℕ) :
    ∃ H : ℕ → ℝ → ℝ,
      (∀ j : ℕ, ∀ x : ℝ, H j (Real.cos x) = Real.cos (j*x)) ∧
      (∀ j : ℕ, ∀ z A, op3583_angular_action 2 z A → A (H j) = (j:ℝ)^2 * H j z) ∧
      (∀ j ≤ p, ∃ c : ℕ → ℝ, ∀ u, H j u = ∑ l ∈ range (p+1), c l * (1-u)^l) := by
  let H := fun (j : ℕ) (u : ℝ) => (Polynomial.Chebyshev.T ℝ j).eval u
  refine ⟨H,?_,?_,?_⟩
  · intro j x
    simp only [H,Polynomial.Chebyshev.T_real_cos,Int.cast_natCast]
  · intro j z A ha
    have hv (P : Polynomial ℝ) :
        A (fun u => P.eval u) =
          z * P.derivative.eval z - (1-z^2) * P.derivative.derivative.eval z := by
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ =>
        rw [show (fun u => (P+Q).eval u) = (fun u => P.eval u) + (fun u => Q.eval u) by
          ext u; simp,map_add,hP,hQ]
        simp only [map_add,Polynomial.eval_add]
        ring
      | monomial n b =>
        have hmono : (fun u : ℝ => Polynomial.eval u (Polynomial.C b * Polynomial.X ^ n)) =
            b • (fun u : ℝ => u^n) := by ext u; simp
        rw [← Polynomial.C_mul_X_pow_eq_monomial,hmono,map_smul,smul_eq_mul,
          Polynomial.derivative_C_mul_X_pow,Polynomial.derivative_C_mul_X_pow]
        cases n with
        | zero => simp [ha.1]
        | succ n =>
          rw [ha.2.2 n]
          simp only [Nat.add_sub_cancel,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
            Polynomial.eval_X,Nat.cast_add,Nat.cast_one]
          cases n with
          | zero => norm_num; ring
          | succ r =>
            simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
            ring
    unfold H
    rw [hv]
    have he := congrArg (Polynomial.eval z)
      (Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T (R := ℝ) (j:ℤ))
    simp only [Function.iterate_succ,Function.iterate_zero,Function.comp_apply,id_eq,
      Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_natCast,Int.cast_natCast] at he
    linarith
  · intro j hj
    let P := Polynomial.Chebyshev.T ℝ (j:ℤ)
    let Q := (1-Polynomial.X : Polynomial ℝ)
    have hQ : Q.natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have hP : P.natDegree ≤ p := by simpa [P] using hj
    have h : (P.comp Q).natDegree < p+1 := by
      apply Nat.lt_succ_of_le
      exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul hP hQ).trans (by simp))
    refine ⟨(P.comp Q).coeff,fun u => ?_⟩
    rw [← Polynomial.eval_eq_sum_range' h,Polynomial.eval_comp]
    simp [P,Q,H]
