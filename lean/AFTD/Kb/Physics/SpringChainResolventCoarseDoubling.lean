import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainResolventIntervalComparability
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_resolvent_coarse_doubling

Topic: classical_mechanics   Node: aa959c5c85c9

Provenance: helper lemma. OP-3551, uniform contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Extending the length-independent argument to gap cap three.

Under the spacing, displacement, discrepancy and product normalization of spring_chain_resolvent_interval_comparability, there is an R≥1 depending only on C. For each row i≤n/2 let p and q interpolate that row of the old and new modes through degree i. At a>0 every new trial of degree at most i agreeing with p at −a has scaled squared norm with denominators x+a at least the old such norm of p divided by R. From a to any b in [a,2a] the logarithm of the absolute evaluation ratio p(−a)/q(−a) changes by at most log(2R).
-/

namespace CradleWalk
open Polynomial CradleScale Finset
noncomputable section
variable {n : ℕ} {x w u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ}
    {p q : ℝ[X]} {a b z R : ℝ} {i : Fin (n+1)}

def norm (x w : Fin (n+1) → ℝ) (a : ℝ) (p : ℝ[X]) :=
  E (CradleScale.wt x w a) (ev x p)

lemma minimum (V : CradleCuts.Spectral x m k) (px : ∀ j, 0 ≤ x j)
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j) (pa : 0<a)
    (dq : q.natDegree ≤ i.val) (e : q.eval (-a) = z*p.eval (-a)) :
    z^2 * norm x V.p a p ≤ norm x V.p a q := by
  have op : ort x V.p p i.val := by
    intro f df
    simp only [proj,vp]
    exact zero_poly V i f df
  obtain ⟨f,df,eq⟩ := vanish (p:=q-C z*p) (a:=a) (d:=i.val)
    ((natDegree_sub_le _ _).trans (max_le dq ((natDegree_C_mul_le _ _).trans dp)))
    (by simp [e])
  have h (j) : z^2 * (CradleScale.wt x V.p a j * (ev x p j)^2) +
       2*z * (V.p j*p.eval (x j)*f.eval (x j)) ≤ CradleScale.wt x V.p a j * (ev x q j)^2 := by
    have rel := eq (x j)
    rw [eval_sub,eval_mul,eval_C] at rel
    have pos := add_pos_of_nonneg_of_pos (px j) pa
    unfold CradleScale.wt ev
    rw [sub_eq_iff_eq_add.mp rel]
    field_simp
    nlinarith only [mul_nonneg (V.pp j).le (sq_nonneg ((x j+a)*f.eval (x j)))]
  have t := sum_le_sum (s:=univ) (fun j _ => h j)
  rw [sum_add_distrib,←mul_sum,←mul_sum,show (∑ j, V.p j*p.eval (x j)*f.eval (x j))=0
    from ort_zero op f df,mul_zero,add_zero] at t
  exact t

lemma changeScale (px : ∀ j, 0 ≤ x j) (pw : ∀ j, 0 ≤ w j) (pa : 0<a)
    (pb : 0<b) (ab : b ≤ 2*a) (p : ℝ[X]) : norm x w a p ≤ 2*norm x w b p := by
  apply ec _ (ev x p)
  intro j
  have ha := add_pos_of_nonneg_of_pos (px j) pa
  have hb := add_pos_of_nonneg_of_pos (px j) pb
  unfold CradleScale.wt
  rw [←mul_div_assoc,div_le_div_iff₀ ha hb]
  nlinarith only [mul_le_mul_of_nonneg_left (show x j + b ≤ 2*(x j+a) by linarith [px j]) (pw j)]

lemma positive (V : CradleCuts.Spectral x m k) (px : ∀ j, 0 ≤ x j)
    (vp : ∀ j, p.eval (x j)=V.v i j) (pa : 0<a) : 0 < norm x V.p a p := by
  apply weighted_pos (fun j => (V.pp j).le) _ px pa
  have h := V.orth i i
  rw [if_pos rfl] at h
  simp only [E,ev,vp,pow_two,←mul_assoc,h]
  exact one_div_pos.mpr (V.hm _)

lemma logs {r s : ℝ} (pr : r ≠ 0) (ps : s ≠ 0) (pR : 1 ≤ R)
    (h : r^2 ≤ (2*R)^2*s^2) : Real.log r - Real.log s ≤ Real.log (2*R) := by
  have h' := Real.log_le_log (sq_pos_of_ne_zero pr) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_pow] at h'
  norm_num at h'
  linarith

lemma estimate (V : CradleCuts.Spectral x m k) (W : CradleCuts.Spectral w M K)
    (px : ∀ j, 0 ≤ x j) (pw : ∀ j, 0 ≤ w j) (pz : 0<z) (pR : 1 ≤ R)
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (w j)=W.v i j)
    (bound : ∀ t, 0<t → ∀ f : ℝ[X], f.natDegree ≤ i.val →
      z * norm w W.p t f ≤ R * norm x V.p t f ∧
      norm x V.p t f ≤ R * (z * norm w W.p t f))
    (pa : 0<a) (pb : 0<b) (ab : b ≤ 2*a) (ba : a ≤ 2*b) :
    Real.log (p.eval (-a)/q.eval (-a))-Real.log (p.eval (-b)/q.eval (-b)) ≤ Real.log (2*R) := by
  have pn (t : ℝ) (pt : 0<t) : p.eval (-t) ≠ 0 := by
    have op : ort x V.p p i.val := by
      intro f df
      simp only [proj,vp]
      exact zero_poly V i f df
    have h := V.orth i i
    rw [if_pos rfl] at h
    apply nonroot dp op px (fun j => (V.pp j).le) _ pt
    simp only [E,ev,vp,pow_two,←mul_assoc,h]
    exact one_div_pos.mpr (V.hm _)
  have qn (t : ℝ) (pt : 0<t) : q.eval (-t) ≠ 0 := by
    have op : ort w W.p q i.val := by
      intro f df
      simp only [proj,vq]
      exact zero_poly W i f df
    have h := W.orth i i
    rw [if_pos rfl] at h
    apply nonroot dq op pw (fun j => (W.pp j).le) _ pt
    simp only [E,ev,vq,pow_two,←mul_assoc,h]
    exact one_div_pos.mpr (W.hm _)
  let r := p.eval (-a)/q.eval (-a)
  let s := p.eval (-b)/q.eval (-b)
  have sr : s ≠ 0 := div_ne_zero (pn _ pb) (qn _ pb)
  have h := minimum (z:=r) W pw dq vq pa dp (div_mul_cancel₀ _ (qn a pa)).symm
  have t := minimum (z:=s⁻¹) V px dp vp pb dq
    (by unfold s; rw [inv_div,div_mul_cancel₀ _ (pn b pb)])
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_ne_zero sr)] at t
  apply logs (div_ne_zero (pn _ pa) (qn _ pa)) sr pR
  have rp : 0 < R := by linarith
  apply le_of_mul_le_mul_right _ (mul_pos pz (positive W pw vq pa))
  calc
    r^2 * (z * norm w W.p a q) ≤ z * norm w W.p a p := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h pz.le
    _ ≤ R * norm x V.p a p := (bound a pa _ dp).1
    _ ≤ R * (2 * norm x V.p b p) := mul_le_mul_of_nonneg_left
      (changeScale px (fun j => (V.pp j).le) pa pb ab p) rp.le
    _ ≤ R * (2 * (s^2 * norm x V.p b q)) := by gcongr
    _ ≤ R * (2 * (s^2 * (R * (z * norm w W.p b q)))) := by gcongr; exact (bound b pb _ dq).2
    _ ≤ R * (2 * (s^2 * (R * (z * (2 * norm w W.p a q))))) := by
      gcongr
      exact changeScale pw (fun j => (W.pp j).le) pb pa ba q
    _ = (2*R)^2 * s^2 * (z * norm w W.p a q) := by ring

end
end CradleWalk

theorem spring_chain_resolvent_coarse_doubling (C : ℝ) (pc : 1 ≤ C) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {u v m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ},
    ∀ (V : CradleCuts.Spectral (fun i => u i^2) m k)
      (W : CradleCuts.Spectral (fun i => v i^2) M K),
    u 0=0 → v 0=0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j-u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j-v i) →
    (∀ j, |v j-u j| ≤ 4) →
    (∀ σ : ℝ, σ^2=1 → ∀ i j : Fin (n+1), i ≤ j →
      |∑ l ∈ Finset.Icc i j, (if (-1:ℝ)^l.val=σ then v l-u l else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-i.val)) →
    ∀ c : ℝ, 0<c →
    c*(W.p 0*CradleWave.P (fun i => v i^2))=V.p 0*CradleWave.P (fun i => u i^2) →
    ∀ i : Fin (n+1), 2*i.val ≤ n →
    ∀ p q : Polynomial ℝ, p.natDegree ≤ i.val → (∀ j, p.eval (u j^2)=V.v i j) →
      q.natDegree ≤ i.val → (∀ j, q.eval (v j^2)=W.v i j) →
    ∀ a : ℝ, 0<a →
    (∀ r : Polynomial ℝ, r.natDegree ≤ i.val → r.eval (-a)=p.eval (-a) →
      (∑ j, V.p j/(u j^2+a)*p.eval (u j^2)^2) ≤
        R*(c*(∑ j, W.p j/(v j^2+a)*r.eval (v j^2)^2))) ∧
    ∀ b : ℝ, a ≤ b → b ≤ 2*a →
      |Real.log (p.eval (-b)/q.eval (-b))-Real.log (p.eval (-a)/q.eval (-a))| ≤
        Real.log (2*R) := by
  obtain ⟨R,pR,h⟩ := spring_chain_resolvent_interval_comparability C pc
  refine ⟨R,pR,?_⟩
  intro n pn u v m M k K V W u0 v0 su sv short cost c cp scale i hi p q dp vp dq vq a pa
  have rev (σ : ℝ) (hs : σ^2=1) (l j : Fin (n+1)) (le : l ≤ j) :
      |∑ t ∈ Finset.Icc l j, (if (-1:ℝ)^t.val=σ then u t-v t else 0)| ≤
        C*Real.sqrt ((j.val:ℝ)+1-l.val) := by
    have e (t : Fin (n+1)) : (if (-1:ℝ)^t.val=σ then u t-v t else 0) =
        -(if (-1:ℝ)^t.val=σ then v t-u t else 0) := by split <;> ring
    simp_rw [e]
    rw [Finset.sum_neg_distrib,abs_neg]
    exact cost _ hs _ _ le
  have inv := h pn W V v0 u0 sv su (fun j => by rw [abs_sub_comm]; exact short j) rev
    c⁻¹ (inv_pos.mpr cp) (by rw [←scale,inv_mul_cancel_left₀ cp.ne'])
  let x := fun j => u j^2
  let y := fun j => v j^2
  have px (j) : 0 ≤ x j := sq_nonneg _
  have py (j) : 0 ≤ y j := sq_nonneg _
  have bound (t : ℝ) (pt : 0<t) (f : Polynomial ℝ) (df : f.natDegree ≤ i.val) :
      c * CradleWalk.norm y W.p t f ≤ R * CradleWalk.norm x V.p t f ∧
      CradleWalk.norm x V.p t f ≤ R * (c * CradleWalk.norm y W.p t f) := by
    have d : 2*f.natDegree ≤ n := by omega
    refine ⟨h pn V W u0 v0 su sv short cost c cp scale t pt f d,?_⟩
    rw [mul_left_comm]
    exact (inv_mul_le_iff₀ cp).mp (inv t pt f d)
  constructor
  · intro r dr e
    have z := CradleWalk.minimum (x:=x) (z:=1) V px dp vp pa dr (by rw [one_mul]; exact e)
    rw [one_pow,one_mul] at z
    exact z.trans (bound a pa _ dr).2
  intro b ab ba
  have pb := pa.trans_le ab
  rw [abs_le]
  exact ⟨by linarith only [CradleWalk.estimate V W px py cp pR dp vp dq vq bound pa pb ba (by linarith)],
    CradleWalk.estimate V W px py cp pR dp vp dq vq bound pb pa (by linarith) ba⟩
