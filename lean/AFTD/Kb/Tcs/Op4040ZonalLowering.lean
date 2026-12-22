import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.SphericalZonalTermJacobiEigen
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# op4040_zonal_lowering

Topic: combinatorics   Node: bdf14cba427a

Provenance: helper lemma. OP-4040, IN-2560. Optimization approach to the signed coefficients in the ordinary spherical design bound of arXiv:2612.00830, for the distance potential question in arXiv:2612.17520. See op4040_nonnegative_low_envelope.

For normalized spherical zonal terms Z in dimension d≥2 and every natural k, (1−t²)Z′_k=k(Z_{k−1}−tZ_k) and (k+d−2)(Z_{k+1}−tZ_k)=k(tZ_k−Z_{k−1}) at every real t. Subtraction in indices is truncated.
-/

open Polynomial
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace ZonalShift
noncomputable def mode (d k : ℕ) : ℝ[X] :=
  let a := ((d:ℝ)-3)/2
  let P := shifted_jacobi_polynomial k a a
  C (P.eval 1)⁻¹ * P

lemma value (d k : ℕ) (x : ℝ) :
    (mode d k).eval ((1+x)/2) = spherical_zonal_term d k x := by
  simp [mode,spherical_zonal_term,div_eq_mul_inv,mul_comm]

lemma norm (d k : ℕ) (hd : 2 ≤ d) : (mode d k).eval 1=1 := by
  simpa using (value d k 1).trans (spherical_zonal_term_one d k hd).1

lemma eig (d k : ℕ) (hd : 2 ≤ d) :
    let a := ((d:ℝ)-1)/2
    JF.L a a (mode d k) = -C ((k:ℝ)*(k+d-2))*mode d k := by
  intro a
  unfold mode
  dsimp only
  have h := spherical_zonal_term_jacobi_eigen d k hd
  dsimp only at h
  unfold JF.L
  rw [derivative_C_mul,derivative_C_mul]
  unfold JF.L at h
  unfold a
  linear_combination C ((shifted_jacobi_polynomial k (((d:ℝ)-3)/2) (((d:ℝ)-3)/2)).eval 1)⁻¹ * h

lemma unique (n : ℕ) (P : ℝ[X]) (a t : ℝ) (ha : 0 < a) (deg : P.natDegree ≤ n)
    (he : JF.L a a P = -C t * P) (hz : P.eval 1=0) : P=0 := by
  induction n generalizing P a t with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero deg)
    rw [eq,eval_C] at hz
    rw [eq,hz,map_zero]
  | succ n ih =>
    have g := congrArg derivative he
    rw [JF.lower_deriv] at g
    have h : JF.L (a+1) (a+1) (derivative P) = -C (t-(a+a))*derivative P := by
      rw [sub_eq_iff_eq_add.mp g]
      simp [derivative_mul]
      ring
    have r := congrArg (fun Q : ℝ[X] => Q.eval 1) he
    simp only [JF.L,JF.σ,JF.τ,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,
      eval_neg,hz,sub_self,mul_zero,zero_mul,mul_one,zero_add] at r
    have z := ih _ _ _ (by positivity) ((natDegree_derivative_le P).trans (by omega))
      h ((mul_eq_zero.mp r).resolve_left (by linarith))
    have eq := eq_C_of_derivative_eq_zero z
    rw [eq,eval_C] at hz
    rw [eq,hz,map_zero]

lemma ladder (a r : ℝ) (P : ℝ[X])
    (h : JF.L a a P = -C (r*(r+2*a-1))*P) :
    let Q := C r*(2*X-1)*P + 2*JF.σ*derivative P
    JF.L a a Q = -C ((r-1)*(r+2*a-2))*Q := by
  intro Q
  have de : derivative Q =
      C (2*(r-r*(r+2*a-1)))*P + C (r+2*a-2)*(2*X-1)*derivative P := by
    simp [Q,JF.L,JF.σ,JF.τ,derivative_mul,Polynomial.C_ofNat] at *
    linear_combination 2 * h
  unfold JF.L
  rw [de]
  simp [Q,JF.L,JF.σ,JF.τ,derivative_mul,Polynomial.C_ofNat] at *
  linear_combination (C r+2*C a-2)*(2*X-1) * h

lemma shift (d k l : ℕ) (hd : 2 ≤ d) (r : ℝ) (h₁ : r*(r+d-2) = (k:ℝ)*(k+d-2))
    (h₂ : (r-1)*(r+d-3) = (l:ℝ)*(l+d-2)) (t : ℝ) :
    r*t*spherical_zonal_term d k t + (1-t^2)*deriv (spherical_zonal_term d k) t =
    r*spherical_zonal_term d l t := by
  let a := ((d:ℝ)-1)/2
  let P := mode d k
  let Q := C r*(2*X-1)*P + 2*JF.σ*derivative P
  have da : (2:ℝ) ≤ d := by exact_mod_cast hd
  have h : JF.L a a Q = -C ((l:ℝ)*(l+d-2))*Q := by
    rw [←h₂,show r+(d:ℝ)-3=r+2*a-2 by unfold a;ring]
    apply ladder
    rw [show r+2*a-1=r+(d:ℝ)-2 by unfold a;ring,h₁]
    exact eig d k hd
  have e : Q - C r*mode d l=0 := by
    refine unique _ _ a ((l:ℝ)*(l+d-2)) (by unfold a; linarith) le_rfl ?_ ?_
    · simpa only [map_one,one_mul] using DualSweep.linear 1 r a _ Q (mode d l) h (eig d l hd)
    simp [Q,P,JF.σ,norm d k hd,norm d l hd]
    <;> ring
  have v := congrArg (fun R : ℝ[X] => R.eval ((1+t)/2)) (sub_eq_zero.mp e)
  simp only [Q,P,JF.σ,eval_add,eval_mul,eval_sub,eval_one,eval_X,eval_C,eval_ofNat,value] at v
  have hr : HasDerivAt (spherical_zonal_term d k) ((derivative P).eval ((1+t)/2)*(1/2)) t := by
    rw [show spherical_zonal_term d k=(fun s => P.eval ((1+s)/2)) by funext; exact (value d k _).symm]
    exact (P.hasDerivAt _).comp t (by simpa using (((hasDerivAt_id' t).const_add 1).div_const 2))
  rw [hr.deriv]
  unfold P
  linear_combination v

lemma smooth (d k : ℕ) : Differentiable ℝ (spherical_zonal_term d k) := by
  rw [show spherical_zonal_term d k=(fun s => (mode d k).eval ((1+s)/2)) by funext; exact (value d k _).symm]
  exact (mode d k).differentiable.comp (show Differentiable ℝ (fun x : ℝ => (1+x)/2) by fun_prop)
end ZonalShift

theorem op4040_zonal_lowering (d : ℕ) (hd : 2 ≤ d) (k : ℕ) (t : ℝ) :
    let Z := spherical_zonal_term d
    (1-t^2)*deriv (Z k) t = (k:ℝ)*(Z (k-1) t - t*Z k t) ∧
    ((k:ℝ)+d-2)*(Z (k+1) t-t*Z k t) = (k:ℝ)*(t*Z k t-Z (k-1) t) := by
  intro Z
  have a : (1-t^2)*deriv (Z k) t = (k:ℝ)*(Z (k-1) t - t*Z k t) := by
    by_cases hk : k=0
    · simp [hk,Z,(spherical_zonal_term_one d k hd).2]
    have h := ZonalShift.shift d k (k-1) hd k rfl (by
      rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one];ring) t
    unfold Z
    linear_combination h
  refine ⟨a,?_⟩
  have b := ZonalShift.shift d k (k+1) hd (-((k:ℝ)+d-2)) (by ring) (by push_cast;ring) t
  unfold Z at *
  linear_combination b - a
