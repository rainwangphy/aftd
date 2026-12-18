import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.LoomisMuBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAuxContinuous

/-!
# bonsai_polynomial_primitive

Topic: combinatorics   Node: 1e4eda15c022

Provenance: helper lemma. For OP-3598, arXiv:2612.18870, Conjecture 6.9 and Corollary 7.7, on repeated substitution with fixed background forests.

A nonzero real polynomial W has a primitive vanishing at zero of degree deg(W)+1 whose values are the integrals from zero.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000

theorem bonsai_polynomial_primitive (W : Polynomial ℝ) (hw : W ≠ 0) :
    ∃ R : Polynomial ℝ, R.natDegree = W.natDegree + 1 ∧
      Polynomial.derivative R = W ∧ ∀ x : ℝ, R.eval x = ∫ t in (0:ℝ)..x, W.eval t := by
  have aux (p : ℝ[X]) : ∃ q : ℝ[X], derivative q = p := by
    induction p using Polynomial.induction_on' with
    | add a b ia ib =>
      obtain ⟨A,rfl⟩ := ia
      obtain ⟨B,rfl⟩ := ib
      exact ⟨A+B,map_add _ _ _⟩
    | monomial n a =>
      refine ⟨monomial (n+1) (a/((n:ℝ)+1)),?_⟩
      rw [derivative_monomial_succ,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨q,hq⟩ := aux W
  let R := q - C (q.eval 0)
  have h : derivative R = W := by simp [R,hq]
  have ne : R.natDegree ≠ 0 := by
    intro z
    apply hw
    rw [←h,eq_C_of_natDegree_eq_zero z,derivative_C]
  refine ⟨R,?_,h,fun x => ?_⟩
  · have t := congrArg natDegree h
    rw [natDegree_derivative] at t
    omega
  have t (y : ℝ) : HasDerivAt (fun u => R.eval u) (W.eval y) y := by
    simpa only [h] using R.hasDerivAt y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => t y)
    (W.continuous.intervalIntegrable _ _)]
  simp [R]
