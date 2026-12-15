import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainComponentFirstVariations
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainMomentStability
import AFTD.Kb.Physics.CradleLogNormFirstVariation
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_signed_flux_stability

Topic: classical_mechanics   Node: 14be5d06d6b9

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let n≥1 and V,W be spectral data for two free chains, with the moment, symmetry, scale and size bounds of CradleScale.Shift V W z c t e L and with x injective. Thus z has relative error at most 0≤e≤1/100 from V.p and matches c W.p through degree n, the squared frequency grids x,y start at zero, xᵢ≥1 for i≠0, xᵢ≤t·2ᴸ, 0<t≤1, t≤V.p₀ mᵢ, c>0, and both mass and spring lists are invariant under reversal. Let Fᵢⱼ be the sum of mₗvₗⱼ for l through i in V. For each i from 0 to n−1 assume the absolute value of ∑ⱼ(zⱼ−V.pⱼ)vᵢⱼ Fᵢⱼ is at most a≥0. Suppose R≥0, T>0, the first contrast is at most R and kᵢ≤R T mⱼ for all i,j. With b=exp(3e+2a+256(L+1)e²), the second contrast is at most b⁶ R and Kᵢ≤b⁶ R T Mⱼ for all i,j.
-/

namespace CradleSignal
open CradleScale Polynomial Finset
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 1600000
variable {n d L r : ℕ} {x y m M w v z : Vec n} {k K : Fin n → ℝ}
    {V : Spectral x m k} {W : Spectral y M K} {t c e a : ℝ}
    {p q g : ℝ[X]}

def factor (e a : ℝ) (L : ℕ) := Real.exp (3*e+2*a+256*((L:ℝ)+1)*e^2)

theorem sqbound (ne : near e w z) (f : Vec n) :
    |∑ j, (z j-w j)*(f j)^2| ≤ e*E w f := by
  rw [E,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg (f j)),abs_sub_comm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (ne j) (sq_nonneg _)

theorem estimate (mom : moments r x z y v) (deg : 2*d ≤ r)
    (inj : Function.Injective x) (x0 : x 0=0) (fl : ∀ i, i≠0 → 1 ≤ x i)
    (pw : ∀ i, 0 ≤ w i) (pe : 0 ≤ e) (se : e ≤ 1/100)
    (ne : near e w z)
    (dp : p.natDegree ≤ d) (dq : q.natDegree ≤ d)
    (p0 : p.eval 0 = 1) (q0 : q.eval 0 = 1)
    (op : ort x w p d) (oq : ort y v q d)
    (pp : 0 < E w (ev x p)) (pq : 0 < E v (ev y q))
    (dk : g=0 ∨ g.natDegree < d)
    (ker : ∀ f : ℝ[X], f.natDegree < d → proj x w f g = f.eval 0)
    (pt : 0<t) (ut : t≤1) (mx : ∀ i, x i ≤ t*2^L)
    (base : w 0 ≠ 0 → t*E w (ev x p) ≤ w 0)
    (corr : |∑ j, (z j-w j)*p.eval (x j)*g.eval (x j)| ≤ a+e) :
    E w (ev x p) ≤ factor e a L*E v (ev y q) ∧ E v (ev y q) ≤ factor e a L*E w (ev x p) := by
  have shift (f : ℝ[X]) (b : f.natDegree ≤ d) : proj x z q f = proj y v q f := by
    have h := mom (q*f) (natDegree_mul_le.trans (by omega))
    simp only [proj,eval_mul,mul_assoc] at h ⊢
    exact h
  have eq : E z (ev x q) = E v (ev y q) := by
    simpa only [E,ev,proj,pow_two,mul_assoc] using shift q dq
  have b : ort x z q d := by
    intro f h;rw [shift f h.le,oq f h]
  have h := cradle_log_norm_first_variation inj x0 fl pw pe se ne dp dq p0 q0 op b pp
    (by rwa [eq]) dk ker pt ut mx base
  dsimp only at h
  rw [eq] at h
  have u : |(E z (ev x p) - E w (ev x p))/E w (ev x p)| ≤ e := by
    rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]
    have diff : E z (ev x p) - E w (ev x p) = ∑ j, (z j-w j)*(ev x p j)^2 := by
      simp only [E,sub_mul,sum_sub_distrib]
    rw [diff]
    exact sqbound ne _
  rw [abs_le] at u corr h
  unfold factor
  constructor
  · rw [←div_le_iff₀ pq,←Real.log_le_iff_le_exp (div_pos pp pq),Real.log_div pp.ne' pq.ne']
    rw [Real.log_div pq.ne' pp.ne'] at h
    linarith only [u.1,corr.1,h.1]
  rw [←div_le_iff₀ pp,←Real.log_le_iff_le_exp (div_pos pq pp)]
  linarith only [u.2,corr.2,h.2]

structure Data (V : Spectral x m k) (W : Spectral y M K) (z : Vec n) (c t e a : ℝ)
    (L : ℕ) : Prop extends Shift V W z c t e L where
  inj : Function.Injective x
  corr : ∀ i : Fin n, |∑ j, (z j-V.p j)*V.v i.castSucc j*F V i j| ≤ a

variable (b : Data V W z c t e a L)
include b

theorem nz : near e V.p z := by
  simpa [wf,near] using b.ne

theorem mass_stable (hn : 1 ≤ n) (i) :
    M i ≤ factor e a L*(c*m i) ∧ c*m i ≤ factor e a L*M i := by
  refine mirrored b.mm b.mm' ?_ i
  intro j hj
  let l : Fin n := ⟨j.val,by omega⟩
  have jl : j=l.castSucc := rfl
  rw [jl]
  obtain ⟨P,Q,p0,dp,op,fp,eq,_,_,_,_,_,⟨g,dg,eg⟩,_⟩ := CradleEdge.polydata V l b.x0
  obtain ⟨q,q0,dq,oq,fq⟩ := mass_poly W b.y0 c l.castSucc
  have pm := V.hm l.castSucc
  have pn := W.hm l.castSucc
  have pc := b.pc
  have ker (f : ℝ[X]) (df : f.natDegree < l.val) : proj x V.p f g=f.eval 0 := by
    calc
      _ = (∑ j, V.p j*f.eval (x j)*F V l j) -
          m l.castSucc*(∑ j, V.p j*V.v l.castSucc j*f.eval (x j)) := by
        rw [proj,mul_sum,←sum_sub_distrib]
        exact sum_congr rfl fun j _ => by rw [eg];ring
      _ = _ := by rw [CradleEdge.represents V l f df.le,zero_poly V l.castSucc f df,mul_zero,sub_zero]
  have corr : |∑ j, (z j-V.p j)*P.eval (x j)*g.eval (x j)| ≤ a+e := by
    have f (j) : P.eval (x j) = V.v l.castSucc j := congrFun eq j
    have r : (∑ j, (z j-V.p j)*P.eval (x j)*g.eval (x j)) =
        (∑ j, (z j-V.p j)*V.v l.castSucc j*F V l j) -
        m l.castSucc*∑ j, (z j-V.p j)*(V.v l.castSucc j)^2 := by
      rw [mul_sum,←sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [f,eg];ring
    rw [r]
    refine (abs_sub _ _).trans (add_le_add (b.corr l) ?_)
    rw [abs_mul,abs_of_pos pm]
    have h := sqbound (nz b) (V.v l.castSucc)
    have t : E V.p (V.v l.castSucc) = 1/m l.castSucc := eq ▸ fp
    rw [t] at h
    refine (mul_le_mul_of_nonneg_left h pm.le).trans ?_
    field_simp;exact le_rfl
  have r := estimate b.mom (show 2*l.val ≤ n by change 2*j.val ≤ n;omega)
    b.inj b.x0 b.floor (fun i => (V.pp i).le) b.pe b.se (nz b)
    dp dq p0 q0 op oq (by rw [fp];positivity) (by rw [fq];positivity) dg ker
    b.pt b.ut b.mx (fun _ => by rw [fp,←mul_div_assoc,mul_one,div_le_iff₀ pm];exact b.start _) corr
  rw [fp,fq] at r
  obtain ⟨r1,r2⟩ := r
  field_simp at r1 r2
  constructor <;> linarith

theorem spring_stable (i) :
    K i ≤ (factor e a L)^3*(c*k i) ∧ c*k i ≤ (factor e a L)^3*K i := by
  refine mirrored b.km b.km' ?_ i
  intro j hj
  have hn : 1 ≤ n := by omega
  obtain ⟨P,Q,_,_,_,_,_,p0,dp,op,fp,eq,_,g,dg,eg⟩ := CradleEdge.polydata V j b.x0
  obtain ⟨q,q0,dq,oq,fq⟩ := spring_poly W b.y0 c j
  have pc := b.pc
  have pm := mp V.hm j
  have pn := mp W.hm j
  have pk := V.hk j
  have pK := W.hk j
  have px (i) : 0 ≤ x i := by
    by_cases h : i=0
    · simp [h,b.x0]
    linarith [b.floor i h]
  have ker (f : ℝ[X]) (df : f.natDegree < j.val) : proj x (xf x V.p) f g=f.eval 0 := by
    calc
      _ = (∑ l, V.p l*f.eval (x l)*F V j l) -
          mass m j*(∑ l, V.p l*V.v j.castSucc l*f.eval (x l)) := by
        rw [proj,mul_sum,←sum_sub_distrib]
        refine sum_congr rfl fun l _ => ?_
        unfold xf
        linear_combination V.p l*f.eval (x l)*eg l
      _ = _ := by rw [CradleEdge.represents V j f df.le,zero_poly V j.castSucc f df,mul_zero,sub_zero]
  have v : near e (xf x V.p) (xf x z) := by
    intro i
    rw [xf,xf,←mul_sub,abs_mul,abs_of_nonneg (px i)]
    linarith only [mul_le_mul_of_nonneg_left (nz b i) (px i)]
  have corr : |∑ i, (xf x z i-xf x V.p i)*Q.eval (x i)*g.eval (x i)| ≤ a+e := by
    have f : E V.p (F V j) = mass m j := by
      obtain ⟨A,dA,t,u⟩ := CradleCompare.prefix_poly V j b.x0
      simpa only [t,u,mul_assoc,←sq,E] using CradleEdge.represents V j A dA
    have r : (∑ i, (xf x z i-xf x V.p i)*Q.eval (x i)*g.eval (x i)) =
        (∑ i, (z i-V.p i)*(F V j i)^2)/mass m j -
        ∑ i, (z i-V.p i)*V.v j.castSucc i*F V j i := by
      rw [sum_div,←sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [eq]
      unfold xf
      field_simp
      linear_combination (z l-V.p l)*F V j l*eg l
    rw [r,add_comm a e]
    refine (abs_sub _ _).trans (add_le_add ?_ (b.corr j))
    rw [abs_div,abs_of_pos pm,div_le_iff₀ pm,←f]
    exact sqbound (nz b) _
  have r := estimate (w:=xf x V.p) (tilt b.mom hn) (show 2*j.val ≤ n-1 by omega)
    b.inj b.x0 b.floor (fun i => mul_nonneg (px i) (V.pp i).le) b.pe b.se v
    dp dq p0 q0 op oq (by rw [fp];positivity) (by rw [fq];positivity) dg ker
    b.pt b.ut b.mx (by simp [xf,b.x0]) corr
  rw [fp,fq] at r
  obtain ⟨r1,r2⟩ := r
  have c0 : 0 < factor e a L := Real.exp_pos _
  have s1 : mass M j ≤ factor e a L*(c*mass m j) := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (mass_stable b hn i).1
  have s2 : c*mass m j ≤ factor e a L*mass M j := by
    simp only [mass,mul_sum]
    exact sum_le_sum fun i _ => (mass_stable b hn i).2
  field_simp at r1 r2
  constructor
  · apply le_of_mul_le_mul_right _ (mul_pos pc (sq_pos_of_pos pm))
    linarith only [r2,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pn.le s1 2)
      (mul_pos c0 pk).le]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos pn)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos pc pm).le s2 2) pK.le
    have q := mul_le_mul_of_nonneg_left r1 pc.le
    linarith only [q,mul_le_mul_of_nonneg_left v c0.le]

end
end CradleSignal

open Finset
set_option maxHeartbeats 1600000

theorem spring_chain_signed_flux_stability {n L : ℕ} (hn : 1 ≤ n)
    {x y z m M : Fin (n+1) → ℝ} {k K : Fin n → ℝ} {c e t a R T : ℝ}
    {V : CradleCuts.Spectral x m k} {W : CradleCuts.Spectral y M K}
    (h : CradleScale.Shift V W z c t e L) (inj : Function.Injective x)
    (pa : 0 ≤ a) (corr : ∀ i : Fin n,
      |∑ j, (z j-V.p j)*V.v i.castSucc j*CradleScale.F V i j| ≤ a)
    (pr : 0 ≤ R) (pT : 0 < T) (old : spring_chain_contrast m k ≤ R)
    (cross : ∀ i j, k i ≤ R*T*m j) :
    let b := Real.exp (3*e+2*a+256*((L:ℝ)+1)*e^2)
    spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*T*M j := by
  let g : CradleSignal.Data V W z c t e a L := ⟨h,inj,corr⟩
  let b := CradleSignal.factor e a L
  change spring_chain_contrast M K ≤ b^6*R ∧ ∀ i j, K i ≤ b^6*R*T*M j
  have cp := h.pc
  have pe := h.pe
  have bp : 1 ≤ b := Real.one_le_exp (by positivity)
  have b0 : 0 < b := by linarith
  rw [spring_chain_contrast_le_iff m k V.hm V.hk] at old
  rw [spring_chain_contrast_le_iff M K W.hm W.hk]
  refine ⟨?_,?_⟩
  · constructor
    · intro i j
      have c1 : M i ≤ b*(c*m i) := (CradleSignal.mass_stable g hn i).1
      have c2 : c*m j ≤ b*M j := (CradleSignal.mass_stable g hn j).2
      have v : b^2 ≤ b^6 := pow_le_pow_right₀ bp (by decide)
      have w := mul_le_mul_of_nonneg_right v (mul_nonneg pr (W.hm j).le)
      linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg b0.le pr),
        mul_le_mul_of_nonneg_left (old.1 i j) (mul_pos b0 cp).le,w]
    · intro i j
      have c1 : K i ≤ b^3*(c*k i) := (CradleSignal.spring_stable g i).1
      have c2 : c*k j ≤ b^3*K j := (CradleSignal.spring_stable g j).2
      linarith only [c1,mul_le_mul_of_nonneg_left c2 (mul_nonneg (pow_nonneg b0.le 3) pr),
        mul_le_mul_of_nonneg_left (old.2 i j) (mul_pos (pow_pos b0 3) cp).le]
  intro i j
  have c1 : K i ≤ b^3*(c*k i) := (CradleSignal.spring_stable g i).1
  have c2 : c*m j ≤ b*M j := (CradleSignal.mass_stable g hn j).2
  have v : b^4 ≤ b^6 := pow_le_pow_right₀ bp (by decide)
  have w := mul_le_mul_of_nonneg_right v (mul_nonneg (mul_nonneg pr pT.le) (W.hm j).le)
  linarith only [c1,mul_le_mul_of_nonneg_left c2 (show 0 ≤ b^3*R*T by positivity),
    mul_le_mul_of_nonneg_left (cross i j) (mul_pos (pow_pos b0 3) cp).le,w]
