import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiAffinePowerTransport
import AFTD.Kb.GameTheoryEconomics.LoomisLamBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.LoomisMuBAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisLamAuxContinuous
import AFTD.Kb.GameTheoryEconomics.MinimaxLoomisMuAuxContinuous
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# bonsai_polynomial_error_vanishes

Topic: combinatorics   Node: 95cdc45d1e41

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 and the hook formulation of Corollary 7.7. Used for reconstruction under repeated forest grafting with a fixed background.

For strictly increasing real polynomials P,Q on [0,1], starting at one and with equal final values, the difference of weighted power integrals with polynomial weights W,D is identically zero if it agrees with a polynomial in every natural exponent.
-/

open Polynomial
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace BonsaiError
open Polynomial
noncomputable section

def mass (P W : ℝ[X]) (k : ℕ) := ∫ x in (0:ℝ)..1, W.eval x * (P.eval x)^k

lemma step (P W : ℝ[X]) (k : ℕ) :
    mass P (W*(P-1)) k = mass P W (k+1) - mass P W k := by
  let g := fun (i : ℕ) (x : ℝ) => W.eval x * (P.eval x)^i
  have c (i : ℕ) : Continuous (g i) := W.continuous.mul (P.continuous.pow i)
  have a : (fun x => (W*(P-1)).eval x * (P.eval x)^k) = fun x => g (k+1) x - g k x := by
    funext x
    unfold g
    rw [eval_mul,eval_sub,eval_one]
    ring
  unfold mass
  rw [a,intervalIntegral.integral_sub ((c _).intervalIntegrable _ _) ((c _).intervalIntegrable _ _)]

lemma drop (p : ℝ[X]) (a : 0 < p.natDegree) :
    (p.comp (X+1) - p).natDegree < p.natDegree := by
  have t : (X+1:ℝ[X]).natDegree = 1 := by simpa using natDegree_X_add_C (1:ℝ)
  have d : (p.comp (X+1)).natDegree = p.natDegree := by rw [natDegree_comp,t,mul_one]
  by_cases z : p.comp (X+1) - p = 0
  · rw [z,natDegree_zero]; exact a
  have n : p ≠ 0 := by intro e; simp [e] at a
  have m : p.comp (X+1) ≠ 0 := by intro e; simp [e] at d; omega
  have l : (p.comp (X+1)).leadingCoeff = p.leadingCoeff := by
    have lc : (X+1:ℝ[X]).leadingCoeff = 1 := by simpa using leadingCoeff_X_add_C (1:ℝ)
    rw [leadingCoeff_comp (by omega),lc,one_pow,mul_one]
  rw [natDegree_lt_iff_degree_lt z,←degree_eq_natDegree n]
  exact degree_sub_lt_right (by rw [degree_eq_natDegree n,degree_eq_natDegree m,d]) n l
end
end BonsaiError

theorem bonsai_polynomial_error_vanishes (P Q : Polynomial ℝ)
    (pm : StrictMonoOn (fun x => P.eval x) (Set.Icc (0:ℝ) 1))
    (qm : StrictMonoOn (fun x => Q.eval x) (Set.Icc (0:ℝ) 1))
    (p0 : P.eval 0 = 1) (q0 : Q.eval 0 = 1) (top : P.eval 1 = Q.eval 1)
    (W D p : Polynomial ℝ)
    (eq : ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, W.eval x * (P.eval x)^k) -
      (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = p.eval (k:ℝ)) :
    ∀ k : ℕ,
      (∫ x in (0:ℝ)..1, W.eval x * (P.eval x)^k) -
      (∫ x in (0:ℝ)..1, D.eval x * (Q.eval x)^k) = 0 := by
  suffices aux : ∀ N : ℕ, ∀ (W D p : Polynomial ℝ), p.natDegree ≤ N →
      (∀ k : ℕ, BonsaiError.mass P W k - BonsaiError.mass Q D k = p.eval (k:ℝ)) →
      ∀ k : ℕ, BonsaiError.mass P W k - BonsaiError.mass Q D k = 0 from
    aux _ W D p le_rfl eq
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A B f hf e
    have constant : ∀ k : ℕ, BonsaiError.mass P A k - BonsaiError.mass Q B k = f.eval 0 := by
      rcases Nat.eq_zero_or_pos f.natDegree with z|z
      · intro k; rw [e,eq_C_of_natDegree_eq_zero z,eval_C,eval_C]
      have a := BonsaiError.drop f z
      have diff : ∀ k : ℕ, BonsaiError.mass P (A*(P-1)) k -
          BonsaiError.mass Q (B*(Q-1)) k = 0 := by
        apply ih _ (lt_of_lt_of_le a hf) _ _ (f.comp (X+1)-f) le_rfl
        intro k
        rw [BonsaiError.step,BonsaiError.step,eval_sub,eval_comp,eval_add,eval_X,eval_one]
        have h := e (k+1)
        rw [Nat.cast_add,Nat.cast_one] at h
        linear_combination h - e k
      intro k
      induction k with
      | zero => simpa using e 0
      | succ k hk =>
        have h := diff k
        rw [BonsaiError.step,BonsaiError.step] at h
        linear_combination hk + h
    have o : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := Set.right_mem_Icc.mpr zero_le_one
    have h := bonsai_affine_power_transport P Q A B pm qm p0 q0 top (f.eval 0) 0
      (by simpa [BonsaiError.mass] using constant) 1 o 1 o top
    have t := constant 0
    simp [BonsaiError.mass,h] at t
    exact fun k => (constant k).trans t.symm
