import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiCoprimeIntegralSeparation

/-!
# bonsai_noncoprime_integral_collision

Topic: combinatorics   Node: de0e51a5a5e5

Provenance: helper lemma. OP-3598, IN-3436. Experiment 66511 recorded the first four weighted moments 2, 4, 26/3 and 20 for both examples. This checks the role of coprimality in bonsai_coprime_integral_separation for general polynomial weights. It makes no claim of a collision between rooted forests.

Two distinct strictly increasing quadratics starting at one and ending at the same value have identical weighted power integrals for every natural exponent, with distinct strictly positive linear weights. Take P(x)=1+x+x² and Q(x)=1+(3x+x²)/2, weighted by their respective derivatives. The two degrees in the coprimality test are both two. Substituting each quadratic changes both integrals to the integral of y^k from 1 to 3, so the affine difference is identically zero.
-/

open Polynomial

private noncomputable def bonsaiDerivCurve (a b : ℝ) : ℝ[X] :=
  C a * X ^ 2 + C b * X + C 1

private lemma bonsaiDerivValue (a b x : ℝ) :
    (bonsaiDerivCurve a b).eval x = a * x ^ 2 + b * x + 1 := by
  simp only [bonsaiDerivCurve, eval_add, eval_mul, eval_C, eval_pow, eval_X]

private lemma bonsaiDerivWeight (a b x : ℝ) :
    (derivative (bonsaiDerivCurve a b)).eval x = a * 2 * x + b := by
  simp only [bonsaiDerivCurve, map_add, derivative_C_mul_X_sq, derivative_C_mul_X,
    derivative_C, add_zero, eval_add, eval_mul, eval_C, eval_X]

private lemma bonsaiDerivMono (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun x => (bonsaiDerivCurve a b).eval x) (Set.Icc (0 : ℝ) 1) := by
  intro x hx y _ h
  simp only [bonsaiDerivValue]
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 h.le 2) ha.le
  have hl := mul_lt_mul_of_pos_left h hb
  linarith only [hq, hl]

private lemma bonsaiDerivSubst (P : ℝ[X]) (k : ℕ) :
    (∫ x in (0 : ℝ)..1, (derivative P).eval x * (P.eval x)^k) =
      ∫ y in P.eval 0..P.eval 1, y^k := by
  simpa only [Function.comp_apply, mul_comm] using
    (intervalIntegral.integral_comp_mul_deriv (a := (0 : ℝ)) (b := 1)
      (f := fun x => P.eval x) (f' := fun x => (derivative P).eval x)
      (g := fun y => y^k) (fun x _ => P.hasDerivAt x)
      (derivative P).continuous.continuousOn (continuous_id.pow k))

open Polynomial in
theorem bonsai_noncoprime_integral_collision :
    ∃ P Q C D : Polynomial ℝ,
      P.natDegree = Q.natDegree ∧ C.natDegree = D.natDegree ∧
      ¬ Nat.Coprime P.natDegree (C.natDegree + 1) ∧
      StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1) ∧
      StrictMonoOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1) ∧
      P.eval 0 = 1 ∧ Q.eval 0 = 1 ∧ P.eval 1 = Q.eval 1 ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < C.eval x) ∧
      (∀ x ∈ Set.Icc (0:ℝ) 1, 0 < D.eval x) ∧
      (∀ k : ℕ, (∫ x in (0:ℝ)..1, C.eval x * (P.eval x)^k) -
        (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = 0) ∧
      P ≠ Q ∧ C ≠ D := by
  let P := bonsaiDerivCurve 1 1
  let Q := bonsaiDerivCurve (1/2) (3/2)
  have hp : P.natDegree = 2 := by
    unfold P bonsaiDerivCurve
    exact natDegree_quadratic (by norm_num)
  have hq : Q.natDegree = 2 := by
    unfold Q bonsaiDerivCurve
    exact natDegree_quadratic (by norm_num)
  have hc : (derivative P).natDegree = 1 := by rw [natDegree_derivative, hp]
  have hd : (derivative Q).natDegree = 1 := by rw [natDegree_derivative, hq]
  have p0 : P.eval 0 = 1 := by norm_num [P, bonsaiDerivValue]
  have q0 : Q.eval 0 = 1 := by norm_num [Q, bonsaiDerivValue]
  have top : P.eval 1 = Q.eval 1 := by norm_num [P, Q, bonsaiDerivValue]
  have diff : derivative P ≠ derivative Q := by
    intro e
    have h := congrArg (fun R : ℝ[X] => R.eval 0) e
    norm_num [P, Q, bonsaiDerivWeight] at h
  refine ⟨P, Q, derivative P, derivative Q, hp.trans hq.symm, hc.trans hd.symm, ?_,
    bonsaiDerivMono 1 1 (by norm_num) (by norm_num),
    bonsaiDerivMono (1/2) (3/2) (by norm_num) (by norm_num), p0, q0, top, ?_, ?_, ?_,
    fun e => diff (congrArg (fun R : ℝ[X] => derivative R) e), diff⟩
  · rw [hp, hc]
    decide
  · intro x hx
    simp only [P, bonsaiDerivWeight]
    linarith only [hx.1]
  · intro x hx
    simp only [Q, bonsaiDerivWeight]
    linarith only [hx.1]
  · intro k
    rw [bonsaiDerivSubst P, bonsaiDerivSubst Q, p0, q0, top, sub_self]
