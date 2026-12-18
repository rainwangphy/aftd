import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalTermJacobiEigen
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op3950_zonal_bridge

Topic: combinatorics   Node: ba9f3b6a5c6b

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

In real dimension d≥2 suppose the functions H through degree m have the spherical angular eigenvalues and the expansion of (1−z)^k for every k≤m with the coefficients of OP-3583. Then for coefficients b each normalized spherical zonal polynomial of degree k≤m equals b k times H k, and is a positive semidefinite kernel on the unit sphere with a finite real Gram factorization.
-/

open Finset Polynomial
set_option maxHeartbeats 2500000
set_option maxRecDepth 4500
namespace DualSweep

lemma unique (n : ℕ) (c : ℝ) (hc : 0<c) (P : ℝ[X]) (deg : P.natDegree ≤ n)
    (eig : JF.L c c P= -C ((n:ℝ)*(n+c+c-1))*P) (zero : P.eval 1=0) : P=0 := by
  induction n generalizing P c with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
    rw [eq,eval_C] at zero
    rw [eq,zero,map_zero]
  | succ n ih =>
    have d := congrArg derivative eig
    rw [JF.lower_deriv] at d
    have dr : JF.L (c+1) (c+1) (derivative P) =
        -C ((n:ℝ)*(n+(c+1)+(c+1)-1))*derivative P := by
      rw [sub_eq_iff_eq_add.mp d]
      simp [derivative_mul]; ring
    have t := congrArg (fun Q : ℝ[X] => Q.eval 1) eig
    simp only [JF.L,JF.σ,JF.τ,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,
      eval_neg,zero,sub_self,mul_zero,zero_mul,mul_one,zero_add] at t
    have h := ih _ (by positivity) _ ((natDegree_derivative_le P).trans (by omega)) dr
      ((mul_eq_zero.mp t).resolve_left (by linarith))
    have e : JF.L c c P=0 := by simp [JF.L,h]
    rw [eig] at e
    have pt : 0 < ((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+c+c-1) := by
      push_cast; apply mul_pos (by positivity); linarith
    exact (mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr (C_ne_zero.mpr pt.ne'))

lemma linear (a b c t : ℝ) (J P : ℝ[X])
    (eJ : JF.L c c J= -C t*J) (eP : JF.L c c P= -C t*P) :
    JF.L c c (C a*J - C b*P) = -C t*(C a*J - C b*P) := by
  simp only [JF.L,map_sub,derivative_C_mul] at *
  linear_combination C a * eJ - C b * eP

end DualSweep

open Polynomial Finset in
theorem op3950_zonal_bridge (d m : ℕ) (hd : 2 ≤ d) (H : ℕ → ℝ → ℝ)
    (hact : ∀ k ≤ m, ∀ z A, op3583_angular_action d z A →
      A (H k) = (k:ℝ)*(k+(d:ℝ)-2)*H k z)
    (hexp : ∀ k ≤ m, ∀ z : ℝ, (1-z)^k =
      ∑ j ∈ range (k+1), op3583_expansion_coefficient d k j 1 * H (k-j) z) :
    ∃ b : ℕ → ℝ, ∀ k ≤ m,
      (∀ z, spherical_zonal_term d k z = b k * H k z) ∧
      ZonalGram.has d (spherical_zonal_term d k) := by
  obtain ⟨P,hP,deg,eig⟩ := DistanceAux.AngularEigenbasis d m H hact hexp
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  let a := ((d:ℝ)-3)/2
  let c := ((d:ℝ)-1)/2
  have pc : 0<c := by unfold c; linarith
  refine ⟨fun k => ((P k).eval 1)⁻¹, ?_⟩
  intro k hk
  have he := fun n (hn : n ≤ k) => hexp n (hn.trans hk)
  have pn : (P k).eval 1 ≠ 0 := by
    intro h
    have ez := DualSweep.unique k c pc (P k) (deg k hk) (eig k hk) h
    obtain ⟨b,hb⟩ := AngularBasis.repr (d := d) (H := H) he
      (fun n hn => hP n (hn.trans hk)) (X^k) (by simp)
    have e : (X^k : ℝ[X]).coeff k = 0 := by
      rw [hb,finsetSum_coeff]
      apply sum_eq_zero
      intro j hj
      rw [coeff_C_mul]
      rcases (Nat.le_of_lt_succ (mem_range.mp hj)).eq_or_lt with rfl|lt
      · simp [ez]
      rw [coeff_eq_zero_of_natDegree_lt ((deg j (lt.le.trans hk)).trans_lt lt),mul_zero]
    simp at e
  let J := shifted_jacobi_polynomial k a a
  have jp : 0 < J.eval 1 := DualSweep.upper k a a (by unfold a; linarith)
  have ej : JF.L c c J = -C ((k:ℝ)*(k+c+c-1))*J := by
    rw [show (k:ℝ)+c+c-1=k+d-2 by unfold c; ring]
    exact spherical_zonal_term_jacobi_eigen d k hd
  have ep := DualSweep.linear ((P k).eval 1) (J.eval 1) c _ J (P k) ej (eig k hk)
  have h := DualSweep.unique k c pc _ ((natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (JF.upper k a a))
    ((natDegree_C_mul_le _ _).trans (deg k hk)))) ep (by simp; ring)
  have eq (z : ℝ) : spherical_zonal_term d k z = ((P k).eval 1)⁻¹ * H k z := by
    rw [hP k hk]
    change J.eval ((1+z)/2) / J.eval 1 = _
    have val := congrArg (fun Q : ℝ[X] => Q.eval ((1+z)/2)) (sub_eq_zero.mp h)
    simp only [eval_mul,eval_C] at val
    field_simp
    linear_combination val
  refine ⟨eq,ZonalGram.sign hd ?_ ?_⟩
  · rw [funext eq]
    exact ZonalGram.both hd (fun n hn => hact n (hn.trans hk)) he _
  intro hn z
  rw [(spherical_zonal_term_one d k hd).1] at hn
  linarith [abs_nonneg (spherical_zonal_term d k (-1))]
