import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherMixedEnergy
import AFTD.Kb.Tcs.JacobiFisherMixedBalance
import AFTD.Kb.Tcs.JacobiFisherMixedRegularity

/-!
# jacobi_fisher_mixed_start

Topic: combinatorics   Node: bfb145adc6ca

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Use the known first moment. After one tilt and the parity shift the Jacobi factor is an eigenfunction with sufficiently large eigenvalue for the balance lemma.

For a,b>0 and a beta weight of positive mass, if q≥3 and p≥128((a+b+3)q)², the mixed moments of the initial Jacobi–Fisher square satisfy the array bounds Reg with d=p+a+b and z equal to its mass.
-/

open Finset Filter Polynomial JF
namespace JFLate
noncomputable section
set_option maxHeartbeats 1450000

end
end JFLate
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_mixed_start (a b : ℝ) (ha : 0<a) (hb : 0<b) {W : Func} (w : good W a b) (pw : 0<W 1)
    (p q : ℕ) (pq : 3≤q) (big : 128*((a+b+3)*q)^2 ≤ p) :
    let f := jacobi_fisher_iterate a b p 0
    JFLate.Reg a b (p+a+b) (W f) q (fun i j => JFLate.V W i j f) := by
  intro f
  let r := (a+b+3)*q
  let m := p/2
  let e := p%2
  let P := shifted_jacobi_polynomial m b (a-1+e)
  have fq : f = X^e*P^2 := rfl
  have q0 : (3:ℝ)≤q := by exact_mod_cast pq
  have pr : 1≤r := by unfold r;nlinarith
  change 128*r^2 ≤ (p:ℝ) at big
  have p0 : (4:ℝ)≤p := by nlinarith
  have hp : 2≤p := by exact_mod_cast (show (2:ℝ)≤p by linarith)
  have pe : 0≤(e:ℝ) := by positivity
  have e1 : (e:ℝ)≤1 := by exact_mod_cast (show e≤1 by unfold e;omega)
  let A := a+e
  let B := b+1
  let U := JFLate.V W e 1
  have eu : good U A B ∧ 0<U 1 := by simpa [U,A,B] using JFLate.beta ha hb w pw e 1
  have hA : 0<A := by unfold A;positivity
  have hB : 0<B := by unfold B;positivity
  have eig : Mode A B m P := by
    unfold P A B
    rw [show a-1+↑e=a+e-1 by ring]
    exact mode0 _ _ _
  have ge : 64*r^4 ≤ (m:ℝ)*(m+A+B-1) := by
    have h : (p:ℝ)≤2*m+1 := by exact_mod_cast (show p≤2*m+1 by unfold m;omega)
    have u : 8*r^2≤(m:ℝ) := by nlinarith
    have v : 8*r^2≤(m:ℝ)+A+B-1 := by unfold B;linarith
    linarith only [mul_le_mul u v (by positivity) (by positivity)]
  have ab : A+B+q ≤ r := by unfold A B r;nlinarith
  have pl : 128*(a+b+3)*q^2 ≤ p+a+b := by
    have t : a+b+3 ≤ (a+b+3)^2 := by nlinarith
    unfold r at big
    linarith only [ha,hb,big,mul_le_mul_of_nonneg_right t (sq_nonneg (q:ℝ))]
  obtain ⟨_,pf,h1,_⟩ := initial a b ha hb w pw p hp
  have h (i j : ℕ) : JFLate.V W i (j+1) f = JFLate.H U P i j := by
    simp only [U,JFLate.H,JFLate.V,tilt_app,JFLate.wt,fq,pow_succ,pow_one]
    congr 1
    ring
  refine jacobi_fisher_mixed_regularity ha hb (by positivity) pq pf pl ?_ ?_ (JFLate.v0 W f) ?_ ?_
  · intro i j
    rw [fq,show JFLate.V W i j (X^e*P^2)=JFLate.H W P (i+e) j by
      simp only [JFLate.H,JFLate.V,tilt_app,JFLate.wt,pow_add]; congr 1; ring]
    exact JFLate.hn ha hb w pw P _ _
  · intro i j
    exact JFLate.split W i j f
  · rw [JFLate.vy,JFLate.v0,JFLate.Y,sub_mul,one_mul,map_sub,eq_div_iff (by positivity)]
    unfold f
    linarith only [h1]
  intro i j ij
  dsimp only
  rw [h i (j+1),h (i+1) j,h i j]
  exact jacobi_fisher_mixed_balance hA hB eu.1 eu.2 eig.eig q ab pr ge i j ij
