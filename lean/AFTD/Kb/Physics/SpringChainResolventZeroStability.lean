import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventCoarseDoubling
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_zero_stability

Topic: classical_mechanics   Node: 487c5cdeb186

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

Let x,y be spectral grids from zero, positive elsewhere, with y≤U and new weights scaled by c to match the atom at zero. Let p,q represent row i by polynomials of degree at most i. Through degree i assume ordinary squared norms compare within factor A in both directions and squared norms weighted by reciprocal positive nodes differ by at most H/U times the old ordinary squared norm, A,H≥1. Then c/Mᵢ ≤ 2A(1+H²)/mᵢ. The reciprocal weight at zero is defined as zero.
-/

namespace CradleWalk
open Polynomial CradleScale Finset
noncomputable section
variable {n : ℕ} {x y w m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {p q g f : ℝ[X]} {i : Fin (n+1)} {c U H A : ℝ}

def cross (x w : Fin (n+1) → ℝ) (p g : ℝ[X]) :=
  ∑ j, w j/x j*p.eval (x j)*g.eval (x j)

lemma vanish_cross (V : CradleCuts.Spectral x m k) (x0 : x 0=0) (px : ∀ j, j≠0 → 0<x j)
    (vp : ∀ j, p.eval (x j)=V.v i j)
    (df : f=0 ∨ f.natDegree < i.val) (eq : ∀ r : ℝ, g.eval r=r*f.eval r) :
    cross x V.p p g = -(V.p 0*f.eval 0) := by
  have op : ort x V.p p i.val := by
    intro t dt
    simp only [proj,vp]
    exact zero_poly V i t dt
  have h := ort_zero op _ df
  have e (j) : V.p j/x j*p.eval (x j)*g.eval (x j) =
      V.p j*p.eval (x j)*f.eval (x j) - if j=0 then V.p 0*f.eval 0 else 0 := by
    by_cases u : j=0
    · subst j
      have p0 : p.eval 0=1 := by rw [←x0,vp,V.dc]
      simp [x0,p0]
    have := px j u
    rw [if_neg u,sub_zero,eq]
    field_simp
  unfold cross
  simp_rw [e]
  rw [sum_sub_distrib]
  unfold proj at h
  simp [h]

lemma square_sub (x w : Fin (n+1) → ℝ) (p g : ℝ[X]) (s : ℝ) :
    norm x w 0 (p+C s*g)-norm x w 0 (p-C s*g) = 4*s*cross x w p g := by
  unfold norm E CradleScale.wt ev cross
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_add,eval_sub,eval_mul,eval_C,add_zero]
  ring

lemma square_add (x w : Fin (n+1) → ℝ) (p g : ℝ[X]) (s : ℝ) :
    E w (ev x (p+C s*g))+E w (ev x (p-C s*g)) =
    2*(E w (ev x p)+s^2*E w (ev x g)) := by
  unfold E ev
  rw [←sum_add_distrib,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [eval_add,eval_sub,eval_mul,eval_C]
  ring

lemma majorize (x w : Fin (n+1) → ℝ) (pw : ∀ j, 0 ≤ w j) (p q : ℝ[X]) :
    E w (ev x q) ≤ 2*(E w (ev x p)+E w (ev x (p-q))) := by
  unfold E ev
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  rw [eval_sub]
  linarith only [mul_nonneg (pw j) (sq_nonneg (2*p.eval (x j)-q.eval (x j)))]

lemma high (W : CradleCuts.Spectral y M K) (y0 : y 0=0) (py : ∀ j, j≠0 → 0<y j)
    (bound : ∀ j, y j ≤ U) (g0 : g.eval 0=0) :
    E W.p (ev y g) ≤ U*norm y W.p 0 g := by
  unfold norm E ev
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  by_cases h : j=0
  · subst j
    simp [CradleScale.wt,y0,g0]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [CradleScale.wt,add_zero,←mul_div_assoc]
  rw [le_div_iff₀ (py j h),mul_comm U]
  exact mul_le_mul_of_nonneg_left (bound j) (W.pp j).le

lemma scalar {u v e r : ℝ} (pa : 1≤A) (ph : 1≤H)
    (gap : v ≤ A*u)
    (step : 4*(1/(A*H))*u ≤ 2*H*(e+(1/(A*H))^2*v))
    (old : r ≤ A*e) :
    2*(r+u) ≤ 2*A*(1+H^2)*e := by
  have ha : 0<A := by linarith
  have hh : 0<H := by linarith
  have h : u ≤ A*H^2*e := by
    field_simp at step
    apply le_of_mul_le_mul_left _ ha
    linarith only [step,gap]
  linarith only [old,h]

end
end CradleWalk

open Polynomial CradleScale in
theorem spring_chain_resolvent_zero_stability {n : ℕ} {x y m M : Fin (n+1) → ℝ}
    {k K : Fin n → ℝ} (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral y M K)
    (x0 : x 0=0) (y0 : y 0=0)
    (px : ∀ j, j≠0 → 0<x j) (py : ∀ j, j≠0 → 0<y j)
    (i : Fin (n+1)) {p q : ℝ[X]} (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (y j)=W.v i j)
    {c A H U : ℝ} (pc : 0<c) (pa : 1≤A) (ph : 1≤H) (pu : 0<U)
    (bound : ∀ j, y j ≤ U) (scale : c*W.p 0=V.p 0)
    (energy : ∀ f : ℝ[X], f.natDegree ≤ i.val →
      c*E W.p (ev y f) ≤ A*E V.p (ev x f) ∧ E V.p (ev x f) ≤ A*(c*E W.p (ev y f)))
    (change : ∀ f : ℝ[X], f.natDegree ≤ i.val →
      U*|c*(∑ j, W.p j/y j*f.eval (y j)^2) - (∑ j, V.p j/x j*f.eval (x j)^2)| ≤
        H*E V.p (ev x f)) :
    c/M i ≤ 2*A*(1+H^2)*(1/m i) := by
  let g := p-q
  have dg : g.natDegree ≤ i.val := (natDegree_sub_le _ _).trans (max_le dp dq)
  have p0 : p.eval 0=1 := by rw [←x0,vp,V.dc]
  have q0 : q.eval 0=1 := by rw [←y0,vq,W.dc]
  have g0 : g.eval 0=0 := by simp [g,p0,q0]
  obtain ⟨f,df,eq⟩ := vanish (a:=0) dg (by simpa using g0)
  simp only [add_zero] at eq
  have a := CradleWalk.vanish_cross V x0 px vp df eq
  have b := CradleWalk.vanish_cross W y0 py vq df eq
  have dif : CradleWalk.cross y W.p p g =
      CradleWalk.norm y W.p 0 g + CradleWalk.cross y W.p q g := by
    unfold CradleWalk.cross CradleWalk.norm E ev CradleScale.wt
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,eval_sub,add_zero]
    ring
  have cancel : c*CradleWalk.cross y W.p p g - CradleWalk.cross x V.p p g =
      c*CradleWalk.norm y W.p 0 g := by
    rw [dif,a,b,←scale];ring
  let s := 1/(A*H)
  have d : (Polynomial.C s*g).natDegree ≤ i.val := (natDegree_C_mul_le _ _).trans dg
  have side (t : ℝ[X]) (dt : t.natDegree ≤ i.val) :
      |U*(c*CradleWalk.norm y W.p 0 t - CradleWalk.norm x V.p 0 t)| ≤ H*E V.p (ev x t) := by
    rw [abs_mul,abs_of_pos pu]
    simpa only [CradleWalk.norm,E,ev,CradleScale.wt,add_zero] using change t dt
  have h1 := (abs_le.mp (side (p+Polynomial.C s*g) ((natDegree_add_le _ _).trans (max_le dp d)))).2
  have h2 := (abs_le.mp (side (p-Polynomial.C s*g) ((natDegree_sub_le _ _).trans (max_le dp d)))).1
  have step : 4*s*(U*(c*CradleWalk.norm y W.p 0 g)) ≤
      2*H*(E V.p (ev x p)+s^2*E V.p (ev x g)) := by
    linarith only [h1,h2,
      congrArg (fun t : ℝ => U*c*t) (CradleWalk.square_sub y W.p p g s),
      congrArg (fun t : ℝ => U*t) (CradleWalk.square_sub x V.p p g s),
      congrArg (fun t : ℝ => H*t) (CradleWalk.square_add x V.p p g s),
      congrArg (fun t : ℝ => 4*s*U*t) cancel]
  have gap : c * E W.p (ev y g) ≤ U*(c*CradleWalk.norm y W.p 0 g) := by
    rw [mul_left_comm U]
    exact mul_le_mul_of_nonneg_left (CradleWalk.high W y0 py bound g0) pc.le
  have cmp := (energy g dg).2.trans (mul_le_mul_of_nonneg_left gap (by linarith))
  have e := CradleWalk.scalar pa ph cmp step (energy p dp).1
  have v : E V.p (ev x p)=1/m i := by
    have a := V.orth i i
    rw [if_pos rfl] at a
    simp only [E,ev,vp,pow_two,←mul_assoc,a]
  have w : E W.p (ev y q)=1/M i := by
    have a := W.orth i i
    rw [if_pos rfl] at a
    simp only [E,ev,vq,pow_two,←mul_assoc,a]
  have upper : E W.p (ev y q) ≤ 2*(E W.p (ev y p)+E W.p (ev y g)) :=
    CradleWalk.majorize y W.p (fun j => (W.pp j).le) p q
  rw [←mul_one_div,←w,←v]
  linarith only [e,gap,mul_le_mul_of_nonneg_left upper pc.le]
