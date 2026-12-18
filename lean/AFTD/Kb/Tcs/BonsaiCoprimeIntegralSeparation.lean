import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiParametricIntegralSeparation

/-!
# bonsai_coprime_integral_separation

Topic: combinatorics   Node: f57b11ae1b7e

Provenance: helper lemma. OP-3598. Separation for adding k copies of one forest to a fixed background forest. The fixed background now may differ on the two sides. Builds on the power comparison of experiment 66167. The algebraic method uses the standard rational curve parametrization criterion and Mathlib RatFunc.finrank_eq_max_natDegree.

Take two strictly increasing polynomials P,Q of equal degree on [0,1], both starting at one and ending at the same value. Weight them by strictly positive polynomials C,D of equal degree, where the degree of P is coprime to one plus the degree of C. If the integrals of C times the kth power of P and of D times the kth power of Q differ by an affine function of k for all natural k, then the two polynomials and the two weights agree.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

theorem bonsai_coprime_integral_separation (P Q C D : Polynomial ℝ)
    (hp : P.natDegree = Q.natDegree) (hc : C.natDegree = D.natDegree)
    (hg : Nat.Coprime P.natDegree (C.natDegree + 1))
    (pm : StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : StrictMonoOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (p0 : P.eval 0 = 1) (q0 : Q.eval 0 = 1) (top : P.eval 1 = Q.eval 1)
    (c : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < C.eval x)
    (d : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 < D.eval x)
    (u v : ℝ) (eq : ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, C.eval x * (P.eval x)^k) -
      (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = u + k * v) :
    P = Q ∧ C = D := by
  refine bonsai_parametric_integral_separation P Q C D hp ?_ pm qm p0 q0 top c d u v eq
  intro R hr _
  have ne : R.natDegree ≠ 0 := by
    intro z
    have t := c 0 (Set.left_mem_Icc.mpr zero_le_one)
    rw [←hr,Polynomial.eq_C_of_natDegree_eq_zero z,Polynomial.derivative_C,Polynomial.eval_zero] at t
    exact lt_irrefl _ t
  have deg : R.natDegree = C.natDegree + 1 := by
    rw [←hr,Polynomial.natDegree_derivative]
    omega
  exact BonsaiParam.rationals P R (by rw [deg]; exact hg)
