import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_origin

Topic: classical_mechanics   Node: 2102ab2a5cfb

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

For two spectral grids starting at zero with positive nodes ≥1/10000 assume their squared norms with weights divided by x+t compare within a factor R≥1 through degree i for every t>0, with new weights scaled by c>0. Let p and q interpolate row i through degree i. If the old squared norm at t=1 of p is at most B times the old weight at zero, B≥1, then 1/(8R²)≤p(−a)/q(−a)≤2 whenever a>0 and 30000R²Ba≤1.
-/

namespace CradleWalk
open Polynomial CradleScale Finset
noncomputable section
variable {n : ℕ} {x w m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    {p q : ℝ[X]} {a t : ℝ} {i : Fin (n+1)}

lemma atom (px : ∀ j, 0 ≤ x j) (pw : ∀ j, 0 ≤ w j) (x0 : x 0=0)
    (pa : 0<a) (p : ℝ[X]) : w 0/a*p.eval 0^2 ≤ norm x w a p := by
  have z := single_le_sum (f:=fun j => CradleScale.wt x w a j*(ev x p j)^2)
    (fun j _ => mul_nonneg (wp px pw pa.le j) (sq_nonneg _)) (mem_univ 0)
  simpa only [norm,E,CradleScale.wt,ev,x0,zero_add] using z

lemma atom_upper (px : ∀ j, 0 ≤ x j) (pw : ∀ j, 0 ≤ w j) (x0 : x 0=0)
    (sep : ∀ j, j≠0 → 1/10000 ≤ x j) (pa : 0<a) (p0 : p.eval 0=1) :
    norm x w a p ≤ w 0/a + 10001*norm x w 1 p := by
  rw [show w 0/a = ∑ j : Fin (n+1), (if j=0 then w 0/a else 0) by simp]

  unfold norm E
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases h : j=0
  · subst j
    simp only [if_true,CradleScale.wt,ev,x0,p0,zero_add,one_pow,mul_one,div_one]
    linarith [pw 0]
  rw [if_neg h,zero_add,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold CradleScale.wt
  have xj := px j
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (show x j+1 ≤ 10001*(x j+a) by linarith [sep j h]) (pw j)]

lemma residual (V : CradleCuts.Spectral x m k) (px : ∀ j, 0 ≤ x j)
    (x0 : x 0=0) (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (pa : 0<a) (dq : q.natDegree ≤ i.val) (q0 : q.eval 0=1) (e : q.eval (-a) = t*p.eval (-a)) :
    (V.p 0/a)*(1-t)^2 + norm x V.p a (C t*p) ≤ norm x V.p a q := by
  have op : ort x V.p p i.val := by
    intro f df
    simp only [proj,vp]
    exact zero_poly V i f df
  obtain ⟨f,df,eq⟩ := vanish (p:=q-C t*p) (a:=a) (d:=i.val)
    ((natDegree_sub_le _ _).trans (max_le dq ((natDegree_C_mul_le _ _).trans dp)))
    (by simp [e])
  have id (j) : CradleScale.wt x V.p a j * (ev x (q-C t*p) j)^2 +
      CradleScale.wt x V.p a j * (ev x (C t*p) j)^2 +
      2*t * (V.p j*p.eval (x j)*f.eval (x j)) =
      CradleScale.wt x V.p a j * (ev x q j)^2 := by
    have rel := eq (x j)
    rw [eval_sub,eval_mul,eval_C] at rel
    have pos := add_pos_of_nonneg_of_pos (px j) pa
    unfold CradleScale.wt ev
    rw [eval_sub,eval_mul,eval_C,sub_eq_iff_eq_add.mp rel]
    field_simp
    ring
  have e1 := sum_congr (s₁:=univ) rfl (fun j _ => id j)
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,show (∑ j, V.p j*p.eval (x j)*f.eval (x j))=0
    from ort_zero op f df,mul_zero,add_zero] at e1
  have h := atom px (fun j => (V.pp j).le) x0 pa (q-C t*p)
  have p0 : p.eval 0=1 := by rw [←x0,vp,V.dc]
  rw [eval_sub,eval_mul,eval_C,q0,p0,mul_one] at h
  exact (add_le_add h le_rfl).trans_eq e1

lemma control {A W E H R t : ℝ} (pE : 0<E) (pR : 1 ≤ R) (pW : 0<W)
    (hi : W ≤ 2*R*E) (lo : E ≤ R*H)
    (atom : 2*R*A ≤ 2*R*W+E) (fit : W*(1-t)^2 + H ≤ A) :
    1/(8*R^2) ≤ t ∧ t ≤ 2 := by
  have f : 2*R*W*(t^2-2*t)+E ≤ 0 := by
    linarith only [atom,lo,mul_le_mul_of_nonneg_left fit (show 0≤2*R by linarith)]
  have g : t^2-2*t < 0 := by
    by_contra! h
    linarith only [f,pE,mul_nonneg (show 0 ≤ 2*R*W by positivity) h]
  have pt : 0 ≤ t := by nlinarith only [g,sq_nonneg t]
  refine ⟨?_,by nlinarith only [g,sq_nonneg (t-2)]⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ pE
  linarith only [f,mul_le_mul_of_nonneg_left hi (show 0≤4*R*t by positivity),
    mul_nonneg (show 0 ≤ 2*R*W by positivity) (sq_nonneg t)]

end
end CradleWalk

open Polynomial in
theorem spring_chain_resolvent_origin {n : ℕ} {x y m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0)
    (sx : ∀ j, j≠0 → 1/10000 ≤ x j) (sy : ∀ j, j≠0 → 1/10000 ≤ y j)
    (i : Fin (n+1)) {p q : ℝ[X]} (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    {c R B a : ℝ} (cp : 0<c) (pR : 1≤R) (pB : 1≤B) (pa : 0<a) (small : 30000*R^2*B*a ≤ 1)
    (base : (∑ j, V.p j/(x j+1)*p.eval (x j)^2) ≤ B*V.p 0)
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
  have up : CradleWalk.norm x V.p 1 p ≤ B*V.p 0 := base
  have tiny : 2*R^2*(10001*(B*V.p 0)) ≤ E := by
    rw [show E=V.p 0/a from rfl,le_div_iff₀ pa]
    linarith only [mul_le_mul_of_nonneg_right small pV.le,
      show 0 ≤ R^2*B*a*V.p 0 by positivity]
  have dn := CradleWalk.atom px (fun j => (V.pp j).le) x0 pa p
  rw [p0,one_pow,mul_one] at dn
  have dn' := CradleWalk.atom py (fun j => (W.pp j).le) y0 pa p
  rw [p0,one_pow,mul_one] at dn'
  have upper : CradleWalk.norm x V.p a p ≤ 2*E := by
    have h := CradleWalk.atom_upper px (fun j => (V.pp j).le) x0 sx pa p0
    have g : 1 ≤ 2*R^2 := by nlinarith
    unfold E at *
    linarith only [h,up,tiny,mul_le_mul_of_nonneg_right g (show 0≤10001*(B*V.p 0) by positivity)]
  have low := CradleWalk.minimum (z:=1) V px dp vp pa dr eq
  rw [one_pow,one_mul] at low
  apply CradleWalk.control (A:=c*CradleWalk.norm y W.p a p) (H:=c*CradleWalk.norm y W.p a r) pE pR pZ
  · apply (mul_le_mul_of_nonneg_left dn' cp.le).trans
    exact (bound _ pa _ dp).1.trans (by rw [mul_comm 2 R,mul_assoc]; exact mul_le_mul_of_nonneg_left upper pos.le)
  · exact dn.trans (low.trans (bound _ pa _ dr).2)
  · have h := CradleWalk.atom_upper py (fun j => (W.pp j).le) y0 sy pa p0
    have u := (bound _ one_pos _ dp).1.trans (mul_le_mul_of_nonneg_left up pos.le)
    unfold Z
    linarith only [mul_le_mul_of_nonneg_left h (show 0≤2*R*c by positivity),
      mul_le_mul_of_nonneg_left u (show 0≤2*R*10001 by positivity),tiny]
  · have h := CradleWalk.residual W py y0 dq vq pa dp p0 e
    unfold Z r
    rw [mul_assoc,←mul_add]
    exact mul_le_mul_of_nonneg_left h cp.le
