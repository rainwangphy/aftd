import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Tcs.JacobiFisherHarmonicGrowth
import AFTD.Kb.Tcs.JacobiFisherHarmonicEnergy
import AFTD.Kb.Tcs.JacobiFisherHarmonicProductBound
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_early_error

Topic: combinatorics   Node: 13ada9ba48cb

Provenance: helper lemma. OP-3727. Bound on the Jacobi iterates motivated by arXiv:2612.17520, Section 4. Apply the product estimate to identical factors in the harmonic cone. Use the exact extra-lowering identity to induct on j, absorbing the derivative of the preceding iterate.

For a≥1/2, b>0, 1≤k<p, 0<x<1 and 50k²≤(1−x)(p−k)², take j+r=k. Then (2k)^r times the absolute rth V derivative of the degree p−j homogenization of the jth Jacobi–Fisher iterate is at most twice the kth lowering of the same starting square with right parameter b+1.
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1800000
lemma rep_join (a b n : ℝ) (j r : ℕ) (f : ℝ[X]) :
    rep a b (j+r) n f = rep a b r (n-j) (rep a b j n f) := by
  induction j generalizing n f with
  | zero => simp [rep]
  | succ j h =>
    rw [Nat.succ_add,rep,rep,h,Nat.cast_succ,show n-1-↑j=n-(↑j+1) by ring]

def H (a b : ℝ) (p n : ℕ) := rep a (b+1) n p (jacobi_fisher_iterate a b p 0)

lemma harm_control (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (pk : 1≤k) (kp : k<p) (x : ℝ) (hx : 0<x) (hy : x<1)
    (size : 50*(k:ℝ)^2≤(1-x)*(p-(k:ℝ))^2)
    (j r : ℕ) (eq : j+r=k) :
    (2*k)^r*|(takeR r (p-(j:ℝ)) (H a b p j)).eval x| ≤ (H a b p k).eval x := by
  let q := (p:ℝ)-k
  have pq : 0<q := sub_pos.mpr (by exact_mod_cast kp)
  have k0 : (0:ℝ)<k := by exact_mod_cast pk
  have h : (p:ℝ)-j=q+r := by
    have g : (j:ℝ)+r=k := by exact_mod_cast eq
    unfold q;linarith
  have h' : (p:ℝ)=q+r+j := by linarith
  let P := fun n (f : ℝ[X]) =>
    (2*k)^r*|(takeR r n f).eval x|≤(rep a (b+1) r n f).eval x
  have base (i l : ℕ) (m : ℝ) (f : ℝ[X]) (z : l≤k) (deg : 2*m+↑i+↑l=q+r)
      (e : Q (a+i) (b+1+l) m f=0) : P (q+r) (term i l f) := by
    let D : Data a (b+1) q i := ⟨f,l,r,m,e,deg⟩
    have g := jacobi_fisher_harmonic_product_bound ha (by linarith : 1≤b+1) hx hy pq k0 size r D D l 0
      (by exact_mod_cast z) (by simp [D,two_mul]) (by simp [D,two_mul]) le_rfl le_rfl
    have t : prod D D l=term i l f := by unfold prod term; simp [D,sq,mul_assoc]
    rw [t,pow_zero,mul_one] at g
    change (2*k)^r*|(takeR r (q+r) (term i l f)).eval x|≤D.vol x
    linarith only [g]
  let e := p%2
  let m := p/2
  let f := shifted_jacobi_polynomial m b (a-1+e)
  have g : Q (a+e) (b+1+↑(0:ℕ)) m f=0 := by
    unfold f
    rw [show a-1+↑e=a+e-1 by ring,Nat.cast_zero,add_zero]
    exact (mode0 _ _ _).eq
  have deg : 2*(m:ℝ)+e+↑(0:ℕ)=q+r+j := by
    rw [←h']
    exact_mod_cast (by unfold m e;omega : 2*m+e+0=p)
  have z := lift_rep ha (by linarith : 1/2≤b+1) k P
    (by intro u v w pv pw
        unfold P at *
        rw [tadd,eval_add,repadd,eval_add]
        exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans
          (by linarith only [pv,pw]))
    (by intro u c v pc pv
        unfold P at *
        rw [tmul,repmul,eval_mul,eval_C,eval_mul,eval_C,abs_mul,abs_of_nonneg pc]
        linarith only [mul_le_mul_of_nonneg_left pv pc])
    (by intro u
        have z : takeR r u 0=0 := by simpa using tmul r u 0 0
        simp [P,z,rep0])
    (q+r) base j e 0 m f g (by omega) deg
  rw [←h',term,pow_zero,mul_one] at z
  unfold H
  rw [←eq,rep_join,h,eq]
  exact z

lemma error_step (a b : ℝ) (p j : ℕ) :
    jacobi_fisher_iterate a b p (j+1)=
      H a b p (j+1)+C (-↑(j+1:ℕ):ℝ)*R (p-(j:ℝ)) (jacobi_fisher_iterate a b p j) := by
  rw [H,←shifted]
  change Q a b (p-(j:ℝ)) (jacobi_fisher_iterate a b p j)=_
  simp [Q,L,τ,R];ring

end
end JFWing
set_option maxHeartbeats 2400000
set_option maxRecDepth 3200

theorem jacobi_fisher_early_error (a b : ℝ) (ha : 1/2≤a) (hb : 0<b)
    (p k : ℕ) (pk : 1≤k) (kp : k<p) (x : ℝ) (hx : 0<x) (hy : x<1)
    (size : 50*(k:ℝ)^2≤(1-x)*(p-(k:ℝ))^2)
    (j r : ℕ) (eq : j+r=k) :
    (2*k)^r*|(JFWing.takeR r (p-(j:ℝ)) (jacobi_fisher_iterate a b p j)).eval x| ≤
      2*(JFWing.H a b p k).eval x := by
  have c := JFWing.harm_control a b ha hb p k pk kp x hx hy size j r eq
  induction j generalizing r with
  | zero =>
    have g : JFWing.H a b p 0=jacobi_fisher_iterate a b p 0 := rfl
    rw [g] at c
    exact c.trans (by linarith only [c,show
      0≤(2*k)^r*|(JFWing.takeR r (p-(↑(0:ℕ):ℝ)) (jacobi_fisher_iterate a b p 0)).eval x| by positivity])
  | succ j ih =>
    have e := ih (r+1) (by omega) (JFWing.harm_control a b ha hb p k pk kp x hx hy size _ _ (by omega))
    rw [pow_succ,JFWing.takeR] at e
    rw [JFWing.error_step,JFWing.tadd,JFWing.tmul,eval_add,eval_mul,eval_C]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    have l : (↑(j+1:ℕ):ℝ)≤k := by exact_mod_cast (by omega : j+1≤k)
    rw [abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (j+1))]
    rw [Nat.cast_succ,←sub_sub] at c ⊢
    push_cast at l
    let z := (JFWing.takeR r (p-(j:ℝ)-1) (R (p-(j:ℝ)) (jacobi_fisher_iterate a b p j))).eval x
    linarith only [c,e,mul_le_mul_of_nonneg_right l (show 0≤(2*k)^r*|z| by positivity)]
