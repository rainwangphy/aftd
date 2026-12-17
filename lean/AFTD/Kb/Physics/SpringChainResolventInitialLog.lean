import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventOrigin
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_initial_log

Topic: classical_mechanics   Node: 3853d9aa0fbe

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For every R,B≥1 there is a uniform bound H on the absolute log ratio of two degree i displacement rows at −z. Assume z>0, both grids start at zero and all other nodes are ≥z/10⁵. The inverse-weighted energy at z of the first row must be ≤B times the contribution of the atom at zero, and all such quadratic forms must compare within R after one common rescaling, through degree i and at every positive parameter.
-/

open Finset Polynomial
set_option maxHeartbeats 3200000
set_option maxRecDepth 3600
namespace CradleTightZero
open CradleWalk CradleScale
variable {n : ℕ} {x w : Fin (n+1) → ℝ} {a : ℝ} {p : ℝ[X]}

lemma atom_upper {b : ℝ} (pb : 0 < b) (px : ∀ j, 0 ≤ x j) (pw : ∀ j, 0 ≤ w j) (x0 : x 0=0)
    (sep : ∀ j, j≠0 → b/100000 ≤ x j) (pa : 0<a) (p0 : p.eval 0=1) :
    norm x w a p ≤ w 0/a + 100001*norm x w b p := by
  rw [show w 0/a = ∑ j : Fin (n+1), (if j=0 then w 0/a else 0) by simp]

  unfold CradleWalk.norm E
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : j=0
  · subst j
    simp only [if_true,CradleScale.wt,ev,x0,p0,zero_add,one_pow,mul_one]
    have := pw 0
    exact le_add_of_nonneg_right (by positivity)
  rw [if_neg h,zero_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold CradleScale.wt
  have xj := px j
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show x j+b ≤ 100001*(x j+a) by linarith [sep j h]) (pw j)]

lemma tiny {z : ℝ} (pz : 0 < z) {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0)
    (sx : ∀ j, j≠0 → z/100000 ≤ x j) (sy : ∀ j, j≠0 → z/100000 ≤ y j)
    (i : Fin (n+1)) {p q : ℝ[X]} (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    {c R B a : ℝ} (cp : 0<c) (pR : 1≤R) (pB : 1≤B) (pa : 0<a) (small : 300000*R^2*B*a ≤ z)
    (base : (∑ j, V.p j/(x j+z)*p.eval (x j)^2) ≤ B*(V.p 0/z))
    (cmp : ∀ t : ℝ, 0<t → ∀ f : ℝ[X], f.natDegree ≤ i.val →
      let U := ∑ j, V.p j/(x j+t)*f.eval (x j)^2
      let Z := c*(∑ j, W.p j/(y j+t)*f.eval (y j)^2)
      Z ≤ R*U ∧ U ≤ R*Z) :
    1/(8*R^2) ≤ p.eval (-a)/q.eval (-a) ∧ p.eval (-a)/q.eval (-a) ≤ 2 := by
  have px (j) : 0 ≤ x j := by by_cases e : j=0; simp [e,x0]; linarith [sx j e]
  have py (j) : 0 ≤ y j := by by_cases e : j=0; simp [e,y0]; linarith [sy j e]
  have op : CradleScale.ort y W.p q i.val := by
    intro f df
    simp only [CradleScale.proj,vq]
    exact CradleScale.zero_poly W i f df
  have ne : q.eval (-a) ≠ 0 := by
    have h := W.orth i i
    rw [if_pos rfl] at h
    apply CradleScale.nonroot dq op py (fun j => (W.pp j).le) _ pa
    simp only [CradleScale.E,CradleScale.ev,vq,pow_two,←mul_assoc,h]
    exact one_div_pos.mpr (W.hm _)
  let t := p.eval (-a)/q.eval (-a)
  let r := Polynomial.C t*q
  have dr : r.natDegree ≤ i.val := (natDegree_C_mul_le _ _).trans dq
  have e : p.eval (-a)=t*q.eval (-a) := (div_mul_cancel₀ _ ne).symm
  have eq : r.eval (-a) = 1*p.eval (-a) := by rw [one_mul,e];simp [r]
  have p0 : p.eval 0=1 := by rw [←x0,vp,V.dc]
  have pV := V.pp 0
  have pW := W.pp 0
  let E := V.p 0/a
  let Z := c*(W.p 0/a)
  have pE : 0<E := div_pos pV pa
  have pZ : 0<Z := mul_pos cp (div_pos pW pa)
  have pos : 0<R := by linarith
  have bound (t : ℝ) (pt : 0<t) (f : ℝ[X]) (df : f.natDegree ≤ i.val) :
      c*CradleWalk.norm y W.p t f ≤ R*CradleWalk.norm x V.p t f ∧
      CradleWalk.norm x V.p t f ≤ R*(c*CradleWalk.norm y W.p t f) := cmp t pt f df
  have up : CradleWalk.norm x V.p z p ≤ B*(V.p 0/z) := base
  have tiny : 2*R^2*(100001*(B*(V.p 0/z))) ≤ E := by
    rw [show E=V.p 0/a from rfl,le_div_iff₀ pa]
    field_simp
    linarith only [small,show 0 ≤ R^2*B*a by positivity]
  have dn := CradleWalk.atom px (fun j => (V.pp j).le) x0 pa p
  rw [p0,one_pow,mul_one] at dn
  have dn' := CradleWalk.atom py (fun j => (W.pp j).le) y0 pa p
  rw [p0,one_pow,mul_one] at dn'
  have upper : CradleWalk.norm x V.p a p ≤ 2*E := by
    have h := atom_upper pz px (fun j => (V.pp j).le) x0 sx pa p0
    have g : 1 ≤ 2*R^2 := by nlinarith
    unfold E at *
    linarith only [h,up,tiny,mul_le_mul_of_nonneg_right g (show 0≤100001*(B*(V.p 0/z)) by positivity)]
  have low := CradleWalk.minimum (z:=1) V px dp vp pa dr eq
  rw [one_pow,one_mul] at low
  apply CradleWalk.control (A:=c*CradleWalk.norm y W.p a p) (H:=c*CradleWalk.norm y W.p a r) pE pR pZ
  · apply (mul_le_mul_of_nonneg_left dn' cp.le).trans
    exact (bound _ pa _ dp).1.trans (by rw [mul_comm 2 R,mul_assoc]; exact mul_le_mul_of_nonneg_left upper pos.le)
  · exact dn.trans (low.trans (bound _ pa _ dr).2)
  · have h := atom_upper pz py (fun j => (W.pp j).le) y0 sy pa p0
    have u := (bound _ pz _ dp).1.trans (mul_le_mul_of_nonneg_left up pos.le)
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left h (show 0≤2*R*c by positivity),
      mul_le_mul_of_nonneg_left u (show 0≤2*R*100001 by positivity),tiny]
  · have h := CradleWalk.residual W py y0 dq vq pa dp p0 e
    unfold Z r
    rw [mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left h cp.le

end CradleTightZero

theorem spring_chain_resolvent_initial_log (R B : ℝ) (pR : 1 ≤ R) (pB : 1 ≤ B) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    {z : ℝ}, 0 < z → x 0=0 → y 0=0 →
    (∀ j, j≠0 → z/100000 ≤ x j) → (∀ j, j≠0 → z/100000 ≤ y j) →
    ∀ (i : Fin (n+1)) {p q : ℝ[X]}, p.natDegree ≤ i.val → (∀ j, p.eval (x j)=V.v i j) →
    q.natDegree ≤ i.val → (∀ j, q.eval (y j)=W.v i j) →
    ∀ c : ℝ, 0<c →
    (∑ j, V.p j/(x j+z)*p.eval (x j)^2) ≤ B*(V.p 0/z) →
    (∀ t : ℝ, 0<t → ∀ f : ℝ[X], f.natDegree ≤ i.val →
      let U := ∑ j, V.p j/(x j+t)*f.eval (x j)^2
      let Z := c*(∑ j, W.p j/(y j+t)*f.eval (y j)^2)
      Z ≤ R*U ∧ U ≤ R*Z) →
    |Real.log (p.eval (-z)/q.eval (-z))| ≤ H := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (300000*R^2*B) (by norm_num : (1:ℝ)<2)
  have rp : 0 < R := by linarith
  let h := |Real.log (1/(8*R^2))|+|Real.log 2|
  refine ⟨h+N*|Real.log (2*R)|,by unfold h;positivity,?_⟩
  intro n x y m M k K V W z pz x0 y0 sx sy i p q dp vp dq vq c cp base cmp
  have px (j) : 0 ≤ x j := by by_cases e : j=0; simp [e,x0]; linarith [sx j e]
  have py (j) : 0 ≤ y j := by by_cases e : j=0; simp [e,y0]; linarith [sy j e]
  let a := z/2^N
  have pa : 0<a := by unfold a;positivity
  have small : 300000*R^2*B*a ≤ z := by
    unfold a
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hN.le pz.le]
  have tr := CradleTightZero.tiny pz V W x0 y0 sx sy i dp vp dq vq cp pR pB pa small base cmp
  let F := fun t => Real.log (p.eval (-t)/q.eval (-t))
  have init : |F a| ≤ h := by
    have l := Real.log_le_log (by positivity) tr.1
    have t := Real.log_le_log (lt_of_lt_of_le (by positivity) tr.1) tr.2
    unfold h F
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1/(8*R^2))),abs_nonneg (Real.log 2)],
      by linarith [le_abs_self (Real.log 2),abs_nonneg (Real.log (1/(8*R^2)))]⟩
  have bound (t : ℝ) (pt : 0<t) (f : ℝ[X]) (df : f.natDegree ≤ i.val) :
      c * CradleWalk.norm y W.p t f ≤ R * CradleWalk.norm x V.p t f ∧
      CradleWalk.norm x V.p t f ≤ R * (c * CradleWalk.norm y W.p t f) := cmp t pt f df
  have each (l : ℕ) : |F (a*2^l)| ≤ h+l*|Real.log (2*R)| := by
    induction l with
    | zero => simpa using init
    | succ l ih =>
      let t := a*2^l
      have pt : 0<t := by unfold t;positivity
      have u : F (t*2)-F t ≤ Real.log (2*R) :=
        CradleWalk.estimate V W px py cp pR dp vp dq vq bound (by positivity) pt (by linarith) (by linarith)
      have v : F t-F (t*2) ≤ Real.log (2*R) :=
        CradleWalk.estimate V W px py cp pR dp vp dq vq bound pt (by positivity) (by linarith) (by linarith)
      rw [pow_succ,←mul_assoc,Nat.cast_succ]
      change |F t| ≤ _ at ih
      change |F (t*2)| ≤ _
      rw [abs_le] at ih ⊢
      constructor <;> linarith only [ih,u,v,le_abs_self (Real.log (2*R))]
  have last := each N
  rw [show a*2^N=z from div_mul_cancel₀ _ (by positivity)] at last
  exact last
