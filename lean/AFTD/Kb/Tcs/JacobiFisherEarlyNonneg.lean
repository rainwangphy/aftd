import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherHarmonicGrowth
import AFTD.Kb.Tcs.JacobiFisherHarmonicEnergy
import AFTD.Kb.Tcs.JacobiFisherHarmonicProductBound
import AFTD.Kb.Tcs.JacobiFisherEarlyError
import AFTD.Kb.Tcs.JacobiFisherOutsideNonneg
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_early_nonneg

Topic: combinatorics   Node: 622eb8cfd0b4

Provenance: original. Related work: OP-3727. Bound on the Jacobi iterates motivated by arXiv:2612.17520, Section 4. The kth iterate equals its harmonic counterpart at right parameter b+1 minus k times the homogeneous V derivative of the preceding iterate. Bound this derivative by the error estimate on the harmonic squares. Combine with the right comparison for the uniform case.

For a≥1/2, b>0, naturals 1≤k<p and x in [0,1] with either 50k²≤(1−x)(p−k)² or the three bounds a≤b, 32k≤b and 33k≤p, the kth Jacobi–Fisher iterate is nonnegative. Its initial polynomial is X^e times the square of the degree floor(p/2) shifted Jacobi polynomial of parameters b,a−1+e with e the parity of p. The lowering at remaining degree n is Q at a,b,n.
-/

open Polynomial JF

set_option maxHeartbeats 2400000
set_option maxRecDepth 3200
lemma JFWing.start_bound (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (pk : 1≤k) (kp : k<p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (size : 50*(k:ℝ)^2≤(1-x)*(p-(k:ℝ))^2) :
    0≤(jacobi_fisher_iterate a b p k).eval x := by
  obtain ⟨l,u⟩ := jacobi_fisher_endpoints_nonneg a b (by linarith) hb p (by omega) k kp.le
  rcases hx.1.eq_or_lt with t|t
  · rwa [←t]
  rcases hx.2.eq_or_lt with e|e
  · rwa [e]
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have d := jacobi_fisher_early_error a b ha hb p (j+1) pk kp x t e size j 1 rfl
  rw [pow_one,JFWing.takeR,JFWing.takeR] at d
  rw [JFWing.error_step,eval_add,eval_mul,eval_C]
  linarith only [d,mul_le_mul_of_nonneg_left (le_abs_self
    ((JF.R (p-(j:ℝ)) (jacobi_fisher_iterate a b p j)).eval x))
    (Nat.cast_nonneg (α:=ℝ) (j+1))]

theorem jacobi_fisher_early_nonneg (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (pk : 1≤k) (kp : k<p) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (size : 50*(k:ℝ)^2≤(1-x)*(p-(k:ℝ))^2 ∨ (a≤b ∧ 32*(k:ℝ)≤b ∧ 33*k≤p)) :
    0≤(jacobi_fisher_iterate a b p k).eval x := by
  by_cases t : 50*(k:ℝ)^2≤(1-x)*(p-(k:ℝ))^2
  · exact JFWing.start_bound a b ha hb p k pk kp x hx t
  obtain ⟨hab,lb,lp⟩ := size.resolve_left t
  let q := (p:ℝ)-k
  let s := a+b+k+1
  have pk' : (1:ℝ)≤k := by exact_mod_cast pk
  have kk : 0<(k:ℝ) := by linarith
  have lq : 32*(k:ℝ)≤q := by
    have z : 33*(k:ℝ)≤p := by exact_mod_cast lp
    unfold q;linarith
  have pq : 0<q := by linarith
  have ps : 0<s := by unfold s;positivity
  have sb : s≤9*b/4 := by unfold s;linarith
  have y := sub_nonneg.mpr hx.2
  change ¬50*(k:ℝ)^2≤(1-x)*q^2 at t
  have t' := lt_of_not_ge t
  have sq : (32*(k:ℝ))^2≤q^2 := by gcongr
  have small : 1-x≤1/20 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos kk)
    linarith only [mul_le_mul_of_nonneg_left sq y,t',sq_nonneg (k:ℝ)]
  have z : x ≤ s*x-a := by
    have c : 17*b/20 ≤ s*x-a := by
      unfold s at *
      linarith only [mul_le_mul_of_nonneg_left small ps.le,sb,kk,hb]
    linarith [hx.2]
  apply jacobi_fisher_outside_nonneg a b ha hb p k (by omega) kp x hx
  dsimp only
  rw [if_pos (hx.1.trans z),JFWing.cover,max_eq_left (sub_nonpos.mpr z),zero_pow (by decide : 2≠0),sub_zero]
  change 4*x*(1-x)*((q-1)*(↑p+a+b+1)) ≤ (s*x-a+x)^2
  have c : 17*b/20 ≤ s*x-a := by
    unfold s at *
    linarith only [mul_le_mul_of_nonneg_left small ps.le,sb,kk,hb]
  have u : 4*x*(1-x)*((q-1)*(↑p+a+b+1)) ≤ 4*(1-x)*(q*(q+s)) := by
    rw [show (p:ℝ)+a+b+1=q+s by unfold q s;ring]
    have : 0≤q-1 := by linarith
    calc
      _ ≤ 4*1*(1-x)*(q*(q+s)) := by gcongr <;> linarith [hx.2]
      _ = _ := by ring
  have v : 4*(1-x)*(q*(q+s))≤(17*b/20)^2 := by
    apply le_of_mul_le_mul_right _ pq
    have t0 : 32*(32*(k:ℝ)^2) ≤ b*q := by
      linarith only [mul_le_mul lb lq (by positivity) hb.le]
    have t1 : (32*(k:ℝ))^2≤b^2 := by gcongr
    linarith only [mul_le_mul_of_nonneg_right t'.le (show 0≤q+s by positivity),
      mul_le_mul_of_nonneg_left sb (sq_nonneg (k:ℝ)),
      mul_le_mul_of_nonneg_left t0 hb.le,mul_le_mul_of_nonneg_right t1 pq.le,
      show 0≤b^2*q by positivity]
  exact u.trans (v.trans (pow_le_pow_left₀ (by positivity) (by linarith [hx.1]) _))
