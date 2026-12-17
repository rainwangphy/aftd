import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuCyclicPhaseRows
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_cyclic_phase_first

Topic: graphs   Node: c961dd56426c

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

For a character of conductor one, the phase sum of the weighted cyclic matching trace over L free nonzero sites with an arbitrary fixed end of length giving at least two sites in all has modulus at most one. The trace modulo X² is 1+X times the sum of weights (that is, 1+X*(sum weights)). Prove this by induction on a product using the constant matrix in LUPhase.base, then use that a nontrivial additive character sums to −1 on the nonzero field elements. LUPhase.sum_first gives the induction over words.
-/

namespace LUPhase
open Polynomial Finset Matrix
variable {F : Type} [Field F]

lemma corner1 (w : List F) : (block w 0 0).coeff 1=w.sum := by
  induction w with
  | nil => simp [block,coeff_one]
  | cons a w ih =>
    rw [block,Matrix.mul_apply,Fin.sum_univ_two,e00,e01,add_mul,one_mul,
      mul_assoc X,mul_assoc X,coeff_add,coeff_add,ih,coeff_X_mul,coeff_X_mul,
      coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,
      (base w).1,(base w).2.2.1,List.sum_cons]
    ring

lemma cycle1 {w : List F} (h : 2 ≤ w.length) : (cycle w).coeff 1=w.sum := by
  rw [cycle,trace_fin_two,coeff_add,corner1]
  suffices (block w 1 1).coeff 1=0 by rw [this,add_zero]
  match w with
  | [] => simp at h
  | [a] => simp at h
  | a::b::w =>
    rw [block,Matrix.mul_apply,Fin.sum_univ_two,e10,e11,neg_mul,neg_mul,
      mul_assoc X,mul_assoc X,coeff_add,coeff_neg,coeff_neg,coeff_X_mul,coeff_X_mul,
      coeff_C_mul,coeff_C_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,
      (base (b::w)).2.1,(base (b::w)).2.2.2]
    simp

lemma same1 {w : List F} (len : 2 ≤ w.length) (P : F[X]) (hp : unit P)
    (hs : w.sum=P.coeff 1) : X^(1+1) ∣ cycle w-P := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [coeff_sub,sub_eq_zero]
  interval_cases n
  · rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
    exact (show eval 0 (cycle w)=1 from LUPhase.const _ (by intro h;simp [h] at len)).trans
      (show eval 0 P=1 from hp).symm
  rw [cycle1 len,hs]

end LUPhase

open LUPhase Finset Polynomial in
theorem lu_cyclic_phase_first {F : Type} [Field F] [Fintype F] (L : ℕ)
    {χ : F[X] → ℂ} (hc : primitive 1 χ)
    (fixed : List F) (hf : 2 ≤ L+fixed.length) :
    ‖∑ w ∈ words F L, χ (cycle (w++fixed))‖ ≤ 1 := by
  classical
  let g (a : F) := χ (1+X*C a)
  have add (a b : F) : g (a+b)=g a*g b := by
    have unit1 (c : F) : unit (1+X*C c) := by simp [unit]
    unfold g
    rw [←hc.2.1 _ _ (unit1 a) (unit1 b)]
    apply hc.2.2.1 _ _ (unit1 _) (prodUnit (unit1 _) (unit1 _))
    exact ⟨-C a*C b,by rw [map_add];ring⟩
  have az : ∑ a ∈ alphabet F, g a = -g 0 := by
    have t : ∑ a, g a =0 := by
      simpa only [pow_one,one_mul,g] using charSum le_rfl hc (one_ne_zero : (1:F)≠0)
    rw [alphabet,sum_erase_eq_sub (mem_univ _),t,zero_sub]
  have amp (a : F) : ‖g a‖=1 := hc.1 _ (by simp [unit])
  have line (n : ℕ) : ‖∑ w ∈ words F n, g (w.sum+fixed.sum)‖=1 := by
    induction n with
    | zero => simp [words,amp]
    | succ n ih =>
      rw [sum_first]
      simp only [List.sum_cons,add_assoc,add _ (_+fixed.sum),←Finset.mul_sum,←Finset.sum_mul]
      rw [az,norm_mul,norm_neg,amp,ih,one_mul]
  have row (w : List F) (hw : w ∈ words F L) :
      χ (cycle (w++fixed))=g (w.sum+fixed.sum) := by
    have nz : 2≤(w++fixed).length := by rw [List.length_append,(mem.mp hw).1]; exact hf
    exact hc.2.2.1 _ _ (LUPhase.const _ (by intro h; simp [h] at nz))
      (by simp [unit]) (same1 nz _ (by simp [unit]) (by simp [coeff_one]))
  exact le_of_eq ((congrArg norm (sum_congr rfl row)).trans (line L))
