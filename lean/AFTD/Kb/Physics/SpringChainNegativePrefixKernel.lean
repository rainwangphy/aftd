import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainHighBandStability
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_negative_prefix_kernel

Topic: classical_mechanics   Node: fa2d06c0d134

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the prefix flux recurrence at −t² to bound its ratio to the positive next displacement. Divide X F+c p by X+t². The quotient reproduces normalized evaluation by division and the old zero-frequency reproducing formula. Test the two-term numerator against this quotient to obtain the exact energy identity.

In a free spectral system with nonnegative injective squared frequencies starting at zero and masses and springs bounded by H>0, let pᵢ interpolate each displacement with degree at most i. For t>0 and every spring i the next displacement P is positive at −t². There exist a polynomial D of degree ≤i and c in [0,tH] with (X+t²)D=X Fᵢ+cP, where Fᵢ is the mass-weighted prefix through i. Pairing against D reproduces evaluation at −t² divided by P(−t²) on degrees ≤i. The sum of (x+t²)D² with spectral weights is exactly kᵢ−c.
-/

open Finset Polynomial CradleScale
set_option maxHeartbeats 2500000
namespace CradlePoint
open CradleCuts hiding P
variable {n : ℕ} {x m : Vec n} {k : Fin n → ℝ} {p : Fin (n+1) → ℝ[X]} {t H : ℝ}

theorem advance {u v a b : ℝ} (pt : 0 < t) (ph : 0 < H)
    (pa : 0 < a) (ah : a ≤ H) (pu : 0 < u) (pb : 0 < b)
    (small : t*b ≤ (1+t)*H*u) (eq : -(t^2)*b=a*(u-v)) :
    0 < v ∧ t*b ≤ H*v := by
  have g : 0 < t^2*b := by positivity
  have uv : u < v := by
    apply lt_of_mul_lt_mul_left _ pa.le
    linarith only [g,eq]
  refine ⟨pu.trans uv,?_⟩
  by_contra! h
  have r : H*v < (1+t)*H*u := h.trans_le small
  have z : v < (1+t)*u := by
    apply lt_of_mul_lt_mul_left _ ph.le
    linarith only [r]
  linarith only [mul_lt_mul_of_pos_left h pt,mul_le_mul_of_nonneg_right ah
    (sub_nonneg.mpr uv.le),eq,mul_lt_mul_of_pos_left z ph, r,
    mul_lt_mul_of_pos_left uv (mul_pos ph pt)]

theorem growth (V : Spectral x m k) (hx : Function.Injective x)
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (pt : 0 < t) (ph : 0 < H) (mh : ∀ i, m i ≤ H) (kh : ∀ i, k i ≤ H)
    (i : Fin n) :
    0 < (p i.succ).eval (-(t^2)) ∧ 0 < CradleOff.total m p i (-(t^2)) ∧
    t*CradleOff.total m p i (-(t^2)) ≤ H*(p i.succ).eval (-(t^2)) := by
  obtain ⟨init,fl⟩ := CradleOff.exact_row V hx dp vp
  let z := -(t^2)
  have step (i : Fin n) (pi : 0 < (p i.castSucc).eval z)
      (pf : 0 < CradleOff.total m p i z)
      (u : t*CradleOff.total m p i z ≤ (1+t)*H*(p i.castSucc).eval z) :=
    advance pt ph (V.hk i) (kh i) pi pf u (fl i z)
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
   induction i using Fin.induction with
   | zero =>
     have h : pre (0 : Fin (n+1+1))={0} := by ext j;simp [pre]
     have f : CradleOff.total m p 0 z = m 0 := by
       simp only [CradleOff.total,Fin.castSucc_zero,h,sum_singleton,init,mul_one]
     have a := step 0 (by rw [Fin.castSucc_zero,init];norm_num) (by rw [f]; exact V.hm _) (by
       rw [f,Fin.castSucc_zero,init]
       linarith only [ph,mul_le_mul_of_nonneg_left (mh 0) pt.le])
     exact ⟨a.1,show 0 < CradleOff.total m p 0 z by rw [f];exact V.hm _,a.2⟩
   | succ i ih =>
     have f := CradleOff.more m p i.castSucc i.succ rfl z
 
     have pi : 0 < (p i.succ.castSucc).eval z := ih.1
     have pf : 0 < CradleOff.total m p i.succ z := by
       rw [f]; exact add_pos ih.2.1 (mul_pos (V.hm _) pi)
     have a := step i.succ pi pf (by
       rw [f]
       have s : t*CradleOff.total m p i.castSucc z ≤ H*(p i.succ.castSucc).eval z := ih.2.2
       linarith only [s,mul_le_mul_of_nonneg_right (mh i.succ.castSucc) (mul_pos pt pi).le])
     exact ⟨a.1,pf,a.2⟩

end CradlePoint

theorem spring_chain_negative_prefix_kernel {n : ℕ} {x m : Fin (n+1) → ℝ}
    {k : Fin n → ℝ} {p : Fin (n+1) → Polynomial ℝ} {t H : ℝ}
    (V : CradleCuts.Spectral x m k) (hx : Function.Injective x)
    (_px : ∀ j, 0 ≤ x j) (x0 : x 0=0)
    (dp : ∀ i, (p i).natDegree ≤ i.val) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (pt : 0 < t) (ph : 0 < H) (mh : ∀ i, m i ≤ H) (kh : ∀ i, k i ≤ H)
    (i : Fin n) :
    0 < (p i.succ).eval (-(t^2)) ∧
    ∃ (D : Polynomial ℝ) (c : ℝ), D.natDegree < i.succ.val ∧ 0 ≤ c ∧ c ≤ t*H ∧
      (∀ r, (r+t^2)*D.eval r = r*CradleOff.total m p i r + c*(p i.succ).eval r) ∧
      (∀ f : Polynomial ℝ, f.natDegree < i.succ.val →
        CradleScale.proj x V.p f D = f.eval (-(t^2))/(p i.succ).eval (-(t^2))) ∧
      (∑ j, V.p j*x j*(D.eval (x j))^2)+t^2*CradleScale.E V.p (CradleScale.ev x D) = k i-c := by
  let P := p i.succ
  let R := p i.castSucc
  let a := t^2
  let T := CradleOff.total m p i
  obtain ⟨pp,pf,ub⟩ := CradlePoint.growth V hx dp vp pt ph mh kh i
  let c := a*T (-a)/P.eval (-a)
  have ce : c*P.eval (-a)=a*T (-a) := div_mul_cancel₀ _ pp.ne'
  have cp : 0 ≤ c := div_nonneg (mul_nonneg (sq_nonneg _) pf.le) pp.le
  have ch : c ≤ t*H := by
    apply le_of_mul_le_mul_right _ pp
    rw [ce]
    unfold a T
    linarith only [mul_le_mul_of_nonneg_left ub pt.le]
  have flux (r : ℝ) : r*T r = k i*(R.eval r-P.eval r) :=
    (CradleOff.exact_row V hx dp vp).2 i r
  let N := C (k i)*R+C (c-k i)*P
  have eq (r : ℝ) : N.eval r=r*T r+c*P.eval r := by
    simp only [N,eval_add,eval_mul,eval_C]
    linarith only [flux r]
  have z : N.eval (-a)=0 := by rw [eq,ce];ring
  have dn : N.natDegree ≤ i.succ.val :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      ((dp _).trans (by simp))) ((natDegree_C_mul_le _ _).trans (dp _)))
  obtain ⟨D,dD,evD⟩ := vanish dn z
  have dd : D.natDegree < i.succ.val := by rcases dD with h|h; simp [h];exact h
  have id (r) : (r+a)*D.eval r = r*T r+c*P.eval r := (evD r).symm.trans (eq r)
  have op (g : ℝ[X]) (dg : g=0 ∨ g.natDegree < i.succ.val) :
      ∑ j, V.p j*P.eval (x j)*g.eval (x j)=0 := by
    simp only [P,vp]
    rcases dg with h|h
    · simp [h]
    exact zero_poly V _ g h
  have ker (f : ℝ[X]) (df : f.natDegree < i.succ.val) :
      ∑ j, V.p j*f.eval (x j)*T (x j)=f.eval 0 := by
    simpa only [T,CradleOff.total,vp,CradleScale.F] using
      CradleEdge.represents V i f (by rw [Fin.val_succ] at df;omega)
  have kp : ∑ j, V.p j*P.eval (x j)*T (x j)=0 := by
    simp only [P,T,CradleOff.total,vp]
    exact (Fdot V i i.succ).trans (if_neg (Fin.castSucc_lt_succ.not_ge))
  have p0 : P.eval 0=1 := by rw [←x0];exact (vp _ _).trans (V.dc _)
  have ro (f : ℝ[X]) (df : f.natDegree < i.succ.val) :
      proj x V.p f D = f.eval (-a)/P.eval (-a) := by
    let r := f.eval (-a)/P.eval (-a)
    obtain ⟨g,dg,ag⟩ := vanish (p:=f-C r*P) (a:=a) (d:=i.succ.val)
      ((natDegree_sub_le _ _).trans (max_le df.le ((natDegree_C_mul_le _ _).trans (dp _))))
      (by rw [eval_sub,eval_mul,eval_C,show r*P.eval (-a)=f.eval (-a) from
        div_mul_cancel₀ _ pp.ne',sub_self])
    have gd : g.natDegree < i.succ.val := by
      rcases dg with h|h
      · simp [h]
      exact h
    calc
      _ = (∑ j, V.p j*f.eval (x j)*T (x j)) -
          r*(∑ j, V.p j*P.eval (x j)*T (x j)) -
          a*(∑ j, V.p j*g.eval (x j)*T (x j)) +
          r*(∑ j, V.p j*P.eval (x j)*D.eval (x j)) +
          c*(∑ j, V.p j*P.eval (x j)*g.eval (x j)) := by
            rw [proj,mul_sum,mul_sum,mul_sum,mul_sum,←sum_sub_distrib,
              ←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
            refine sum_congr rfl fun j _ => ?_
            have h := ag (x j)
            rw [eval_sub,eval_mul,eval_C] at h
            linear_combination V.p j*(D.eval (x j)-T (x j))*h + V.p j*g.eval (x j)*id (x j)
      _ = _ := by
        rw [kp,op _ dD,op _ dg,ker f df,ker g gd]
        have h := ag 0
        rw [eval_sub,eval_mul,eval_C,p0] at h
        change _ = r
        linarith only [h]
  refine ⟨pp,D,c,dd,cp,ch,id,ro,?_⟩
  have lr := ro R ((dp i.castSucc).trans_lt (by simp))
  have ee : (∑ j, V.p j*((x j+a)*D.eval (x j))*D.eval (x j)) = k i-c := by
    calc
      _ = k i*proj x V.p R D + (c-k i)*(∑ j, V.p j*P.eval (x j)*D.eval (x j)) := by
        rw [proj,mul_sum,mul_sum,←sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [←evD]
        unfold N
        rw [eval_add,eval_mul,eval_mul,eval_C,eval_C]
        ring
      _ = _ := by
        rw [op _ dD,lr,mul_zero,add_zero,←mul_div_assoc,div_eq_iff pp.ne']
        linarith only [flux (-a),ce]
  rw [←ee,E,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold ev a; ring
