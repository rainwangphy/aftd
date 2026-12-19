import AFTD.Prelude
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# finite_poisson_centered_count_moment_recurrence

Topic: online_algorithms   Node: 204adbd5985f

Provenance: helper lemma. Helper for the arbitrary-order quadrature argument for OP-3053, derived here.

Every finite weighted count rule with the first d+2 Poisson binomial moments obeys the exact recurrence for the centered moment of degree d+2.
-/

set_option maxHeartbeats 1800000
open Finset Polynomial

private theorem finite_factorial_moments_polynomial_shift_identity {I : Type*} [Fintype I]
    (d : ℕ) (k : ℝ) (a : I → ℕ) (w : I → ℝ)
    (mom : ∀ j ≤ d+1, (∑ i, w i * ((a i).choose j:ℝ)) = k^j/j.factorial)
    (P : ℝ[X]) (deg : P.natDegree ≤ d) :
    (∑ i, w i * ((a i:ℝ) * P.eval (a i:ℝ))) =
      k * ∑ i, w i * P.eval ((a i:ℝ)+1) := by
  classical
  let F := descPochhammer ℝ
  have fact (j : ℕ) (hj : j ≤ d+1) : (∑ i, w i * (F j).eval (a i:ℝ)) = k^j := by
    have h := mom j hj
    simp_rw [Nat.cast_choose_eq_descPochhammer_div, ← mul_div_assoc] at h
    rw [← sum_div] at h
    exact (div_left_inj' (by positivity : (j.factorial:ℝ) ≠ 0)).mp h
  have gen (j : ℕ) (hj : j ≤ d) :
      (∑ i, w i * ((a i:ℝ)*(F j).eval (a i:ℝ))) = k*∑ i, w i*(F j).eval ((a i:ℝ)+1) := by
    have prod_id (u : ℝ) : u*(F j).eval u = (F (j+1)).eval u + (j:ℝ)*(F j).eval u := by
      rw [show (F (j+1)).eval u = (F j).eval u*(u-j) from descPochhammer_succ_eval j u]
      ring
    have lhs : (∑ i, w i*((a i:ℝ)*(F j).eval (a i:ℝ))) =
        k^(j+1)+(j:ℝ)*k^j := by
      simp_rw [prod_id,mul_add,show ∀ i, w i*((j:ℝ)*(F j).eval (a i:ℝ)) =
        (j:ℝ)*(w i*(F j).eval (a i:ℝ)) by intro;ring]
      rw [sum_add_distrib,← mul_sum,fact (j+1) (by omega),fact j (by omega)]
    rw [lhs]
    cases j with
    | zero =>
      have mass := fact 0 (by omega)
      simpa [F] using congrArg (fun t : ℝ => k*t) mass.symm
    | succ j =>
      have shift (u : ℝ) : (F (j+1)).eval (u+1) =
          (F (j+1)).eval u + (j+1:ℕ)*(F j).eval u := by
        have plus : (F (j+1)).eval (u+1) = (u+1)*(F j).eval u := by
          simp [F,descPochhammer_succ_left,eval_comp]
        rw [plus,show (F (j+1)).eval u = (F j).eval u*(u-j) from descPochhammer_succ_eval j u]
        push_cast; ring
      simp_rw [shift,mul_add,show ∀ i, w i*((j+1:ℕ)*(F j).eval (a i:ℝ)) =
        (j+1:ℕ)*(w i*(F j).eval (a i:ℝ)) by intro;ring]
      rw [sum_add_distrib,←mul_sum,fact (j+1) (by omega),fact j (by omega)]
      push_cast; ring
  let S : Polynomial.Sequence ℝ := ⟨F, fun j => by
    rw [Polynomial.degree_eq_natDegree (monic_descPochhammer ℝ j).ne_zero]
    simp⟩
  have mem : P ∈ Submodule.span ℝ (S '' Set.Iic d) := by
    rw [S.span_degreeLE (fun i _ => by
      change IsUnit (descPochhammer ℝ i).leadingCoeff
      rw [(monic_descPochhammer ℝ i).leadingCoeff]; exact isUnit_one), Polynomial.mem_degreeLE]
    exact degree_le_of_natDegree_le deg
  clear deg
  induction mem using Submodule.span_induction with
  | mem Q hQ => obtain ⟨i,hi,rfl⟩ := hQ; exact gen i hi
  | zero => simp
  | add Q T _ _ hQ hT =>
    simp only [eval_add,mul_add,sum_add_distrib]
    linarith only [hQ,hT]
  | smul c Q _ hQ =>
    simp only [eval_smul,smul_eq_mul]
    simp_rw [show ∀ i, w i*((a i:ℝ)*(c*Q.eval (a i:ℝ))) = c*(w i*((a i:ℝ)*Q.eval (a i:ℝ))) by intro; ring]
    simp_rw [show ∀ i, w i*(c*Q.eval ((a i:ℝ)+1)) = c*(w i*Q.eval ((a i:ℝ)+1)) by intro;ring]
    rw [←mul_sum,←mul_sum,hQ]; ring

theorem finite_poisson_centered_count_moment_recurrence {I : Type*} [Fintype I]
    (d : ℕ) (k : ℝ) (a : I → ℕ) (w : I → ℝ)
    (mom : ∀ j ≤ d+2, (∑ i, w i * ((a i).choose j:ℝ)) = k^j/j.factorial) :
    (∑ i, w i*((a i:ℝ)-k)^(d+2)) =
      k * ∑ j ∈ range (d+1), ((d+1).choose j:ℝ) * ∑ i, w i*((a i:ℝ)-k)^j := by
  let P : ℝ[X] := (X-C k)^(d+1)
  have deg : P.natDegree ≤ d+1 := by
    apply (natDegree_pow_le (p := X-C k) (n := d+1)).trans
    simp
  have shift := finite_factorial_moments_polynomial_shift_identity (d+1) k a w mom P deg
  simp only [P,eval_pow,eval_sub,eval_X,eval_C] at shift
  have id (u : ℝ) : (u+1-k)^(d+1) = (u-k)^(d+1) +
      ∑ j ∈ range (d+1), ((d+1).choose j:ℝ)*(u-k)^j := by
    rw [show u+1-k = (u-k)+1 by ring,add_pow,sum_range_succ]
    simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _; ring
  simp only [id, mul_add, show ∀ i : I, ∀ f : ℕ → ℝ, w i * (∑ j ∈ range (d+1), f j) = ∑ j ∈ range (d+1), w i * f j by intro i f; rw [mul_sum]] at shift
  rw [sum_add_distrib,sum_comm (s := univ) (t := range (d+1))] at shift
  have changeSum (j : ℕ) : (∑ i,w i*(((d+1).choose j:ℝ)*((a i:ℝ)-k)^j)) =
      ((d+1).choose j:ℝ)*∑ i,w i*((a i:ℝ)-k)^j := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  simp_rw [changeSum] at shift
  have lower (i : I) : w i*((a i:ℝ)-k)^(d+2) =
      w i*((a i:ℝ)*((a i:ℝ)-k)^(d+1)) - k*(w i*((a i:ℝ)-k)^(d+1)) := by
    rw [show d+2=(d+1)+1 by omega,pow_succ]; ring
  simp only [lower,sum_sub_distrib,←mul_sum]
  linarith only [shift]
