import AFTD.Prelude
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuGirthShiftCount
import AFTD.Kb.Tcs.LuLinearFraction
import AFTD.Kb.Tcs.LuEdgeCycleMatchingHalves
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount
import AFTD.Kb.Tcs.LuTransferFixedBound
import AFTD.Kb.Tcs.LuTransferDet
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuCycleHalfTrace
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuGirthFactorCriterion
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# lu_edge_lift_matching_bounds

Topic: graphs   Node: 583b67da7192

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

For m at least two over a finite field of odd characteristic, the number of matching pairs of half words of length 2m lies between the sizes of the regular and unrestricted lift spaces of order m.
-/

set_option maxHeartbeats 2800000

namespace LUWide
open Polynomial Finset LUWalk LUEdge LURed Classical
variable {F : Type} [Field F] {k n m : ℕ} {u v : List F}
noncomputable section



open LUCount LUShift LUCurve
variable {D E Y Z P Q : F[X]} {c d K a b : F}

def rb (D : F[X]) := X*expand F 2 D

def aa (m : ℕ) (Y : F[X]) := X^(2*m)-expand F 2 Y

theorem rb_mon (hm : D.Monic) : (rb D).Monic := monic_X.mul (hm.expand (by decide))

theorem rb_degree (hm : D.Monic) (hd : D.natDegree=m-1) (h : 0 < m) :
    (rb D).degree = ↑(2*m-1) := by
  rw [degree_eq_natDegree (rb_mon hm).ne_zero,rb,natDegree_mul X_ne_zero
    ((expand_ne_zero (by decide : 0 < 2)).mpr hm.ne_zero),natDegree_expand,natDegree_X,hd]
  congr 1
  omega

theorem even_subst (P : F[X]) : (expand F 2 P).comp (-X)=expand F 2 P := by
  rw [expand_eq_comp_X_pow,comp_assoc,pow_comp,X_comp,neg_sq]

theorem aa_eval (hm : 0 < m) (Y : F[X]) : (aa m Y).eval 0 = -Y.eval 0 := by
  simp [aa,expand_eq_comp_X_pow,eval_comp,zero_pow (by omega : 2*m ≠ 0)]

theorem exp_low (h : Low Y m) : Low (expand F 2 Y) (2*m-1) := by
  by_cases he : Y=0
  · intro j _;simp [he]
  exact low_of_deg (by rw [natDegree_expand];have := h.deg he;omega)

theorem rb_dvd (h : D.Monic) (m : ℕ) (Y Z : F[X]) (K : F) :
    rb D ∣ aa m Y * expand F 2 Z - C K ↔ X*D ∣ (X^m-Y)*Z-C K := by
  have e := subst2_dvd (P:=(X^m-Y)*Z-C K) 2 h
  simpa only [rb,aa,subst2,LUCount.c,show 1-2%2=1 by decide,pow_one,map_sub,map_mul,
    map_pow,expand_X,expand_C,←pow_mul] using e

structure Col (m : ℕ) (u : List F) (c : F) (D Y : F[X]) : Prop where
  len : u.length=2*m
  nz : ∀ x ∈ u, x ≠ 0
  ne : c ≠ 0
  mon : D.Monic
  deg : D.natDegree=m-1
  low : Low Y m
  high : lu_transfer u 0 0 = C u.prod * aa m Y
  bot : lu_transfer u 1 0 = C c * rb D

theorem Col.prod (h : Col m u c D Y) : u.prod ≠ 0 :=
  List.prod_ne_zero fun e => h.nz 0 e rfl

theorem Col.val (h : Col m u c D Y) (hm : 0 < m) : u.prod*(-Y.eval 0)=1 := by
  have e := (LUJac.zero_diag u (by rw [h.len,even_iff_two_dvd];simp)).1
  rwa [h.high,eval_mul,eval_C,aa_eval hm] at e

theorem Col.single (h : Col m u c D Y) (g : Col m u d E Z) : c=d ∧ D=E ∧ Y=Z := by
  have hh := h.bot.symm.trans g.bot
  have he := congrArg leadingCoeff hh
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_C,
    (rb_mon h.mon).leadingCoeff,(rb_mon g.mon).leadingCoeff,mul_one,mul_one] at he
  subst d
  have hd := mul_left_cancel₀ (C_ne_zero.mpr h.ne) hh
  have hz := mul_left_cancel₀ (C_ne_zero.mpr h.prod) (h.high.symm.trans g.high)
  exact ⟨rfl,expand_injective (by decide : 0 < 2) (mul_left_cancel₀ X_ne_zero hd),
    expand_injective (by decide : 0 < 2) (sub_right_inj.mp hz)⟩

theorem Col.unique (h : Col m u c D Y) (g : Col m v c D Y) (hm : 0 < m) : u=v := by
  have he := mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (h.val hm)) ((h.val hm).trans (g.val hm).symm)
  apply column_unique h.nz g.nz (h.len.trans g.len.symm) one_ne_zero one_ne_zero
  · rw [h.high,g.high,he]
  · rw [h.bot,g.bot]

theorem col_top (h2 : (2:F) ≠ 0) (hl : u.length=2*m) (hn : ∀ x ∈ u, x ≠ 0) :
    ∃ Y : F[X], Low Y m ∧ lu_transfer u 0 0 = C u.prod * aa m Y := by
  have hp := List.prod_ne_zero (fun e => hn 0 e rfl)
  let A := X^(2*m)-C u.prod⁻¹ * lu_transfer u 0 0
  have hs := (LUFrac.straight_word u hn _ (inv_ne_zero hp)).parity.1
  rw [hl,(even_iff_two_dvd.mpr (dvd_mul_right 2 m)).neg_one_pow,one_mul] at hs
  have he : A.comp (-X) = A := by
    rw [show A=X^(2*m)-C u.prod⁻¹ * lu_transfer u 0 0 from rfl,sub_comp,pow_comp,X_comp,pow_mul,neg_sq,←pow_mul,hs]
  let Y := contract 2 A
  have hY : expand F 2 Y=A := even_polynomial h2 he
  have hA : Low A (2*m) := by
    intro j hj
    rw [show A=X^(2*m)-C u.prod⁻¹ * lu_transfer u 0 0 from rfl,coeff_sub,coeff_X_pow,coeff_C_mul]
    split
    next h =>
      rw [show j=u.length by omega,(top u).1,inv_mul_cancel₀ hp,sub_self]
    next => rw [(top u).2.1 _ (by omega),mul_zero,sub_self]
  refine ⟨Y,?_,?_⟩
  · intro i hi
    rw [←coeff_expand_mul' (by decide : 0 < 2),hY]
    exact hA _ (by omega)
  · rw [aa,hY,show A=X^(2*m)-C u.prod⁻¹ * lu_transfer u 0 0 from rfl,sub_sub_cancel,←mul_assoc,←map_mul,mul_inv_cancel₀ hp,map_one,one_mul]

theorem col_of_bot (h2 : (2:F) ≠ 0) (hl : u.length=2*m) (hn : ∀ x ∈ u, x ≠ 0)
    (hc : c ≠ 0) (hd : D.Monic) (hD : D.natDegree=m-1)
    (hb : lu_transfer u 1 0 = C c * rb D) : ∃ Y, Col m u c D Y := by
  obtain ⟨Y,hy,h⟩ := col_top h2 hl hn
  exact ⟨Y,hl,hn,hc,hd,hD,hy,h,hb⟩

theorem col_exists (h2 : (2:F) ≠ 0) (hm : 0 < m) (hl : u.length=2*m)
    (hn : ∀ x ∈ u, x ≠ 0) : ∃ c D Y, Col m u c D Y := by
  let B := lu_transfer u 1 0
  have hd : B.degree=↑(2*m-1) := by
    have h := LUFrac.size_second u hn (by rintro rfl;simp at hl;omega) 1 one_ne_zero
    simpa [B,hl] using h
  have hB : B ≠ 0 := by intro e;simp [e] at hd
  let c := B.leadingCoeff
  have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hB
  have hs := (LUFrac.straight_word u hn _ (inv_ne_zero hc)).parity.2
  rw [hl] at hs
  obtain ⟨D,H⟩ := sign_exists (n:=2*m+1) h2 hs
  rw [show (2*m+1)%2=1 by omega] at H
  have hb : C c⁻¹*B=rb D := by simpa [rb,subst2] using H
  have hd' : D.Monic := (subst2_mon 1).mp (H ▸
    (monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hc) : (C c⁻¹*B).Monic))
  have hh : D.natDegree=m-1 := by
    have e := congrArg natDegree H
    rw [natDegree_C_mul (inv_ne_zero hc),subst2_deg _ hd'.ne_zero] at e
    change B.natDegree=_ at e
    rw [natDegree_eq_of_degree_eq_some hd] at e
    omega
  refine ⟨c,D,col_of_bot h2 hl hn hc hd' hh ?_⟩
  rw [←hb,←mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,one_mul]


theorem diag_iff (hm : 0 < m) (hu : Col m u c D Y) (hv : Col m v d D Z)
    (hk : -(u.prod*v.prod)*K=1) :
    lu_transfer v 0 0 - lu_transfer u 1 1=C v.prod*X^(2*m) ↔ X*D ∣ (X^m-Y)*Z-C K := by
  let W := -C v.prod * expand F 2 Z
  have hunit : IsUnit (C (-(u.prod*v.prod))) :=
    (isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero hu.prod hv.prod))).map C
  have eq : C (-(u.prod*v.prod)) * (aa m Y * expand F 2 Z - C K) =
      lu_transfer u 0 0 * W - C 1 := by
    rw [mul_sub,←map_mul,hk,hu.high,map_neg,map_mul]
    unfold W;ring
  have dt := even_det (by simp) hu.len
  rw [Matrix.det_fin_two,hu.bot] at dt
  have he : lu_transfer u 0 0*lu_transfer u 1 1 - C 1 = rb D*(C c*lu_transfer u 0 1) := by
    rw [map_one];linear_combination dt
  have hiff : lu_transfer v 0 0 - lu_transfer u 1 1=C v.prod*X^(2*m) ↔ W=lu_transfer u 1 1 := by
    rw [hv.high]
    unfold W aa
    constructor <;> intro h <;> linear_combination h
  rw [hiff,← rb_dvd hu.mon,←hunit.dvd_mul_left,eq]
  constructor
  · intro h
    rw [h,he]
    exact dvd_mul_right _ _
  · intro h
    apply LUFrac.cancel_factor one_ne_zero he h
    apply lt_of_le_of_lt (degree_sub_le _ _) (max_lt _ _)
    · rw [rb_degree hu.mon hu.deg hm]
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro j hj
      rw [show W= -C v.prod * expand F 2 Z from rfl,neg_mul,coeff_neg,coeff_C_mul,exp_low hv.low _ hj,mul_zero,neg_zero]
    · rw [rb_degree hu.mon hu.deg hm]
      apply (degree_lt_iff_coeff_zero _ _).mpr
      intro j hj
      exact LUFrac.small11 u (by rintro rfl;have := hu.len;simp at this;omega) j
        (by have := hu.len;omega)

theorem off_iff (hm : 0 < m) (hu : Col m u c D Y) (hv : Col m v (-c) D Z)
    (h1 : lu_transfer v 0 0 - lu_transfer u 1 1=C v.prod*X^(2*m))
    (h2 : lu_transfer u 0 0 - lu_transfer v 1 1=C u.prod*X^(2*m)) :
    X^(2*m-1) ∣ lu_transfer v 0 1 + lu_transfer u 0 1 ↔ D ∣ Y-Z := by
  have du := even_det (by simp) hu.len
  have dv := even_det (by simp) hv.len
  rw [Matrix.det_fin_two,hu.high,hu.bot] at du
  rw [Matrix.det_fin_two,hv.high,hv.bot,map_neg] at dv
  rw [hv.high] at h1
  rw [hu.high] at h2
  have he : C c * rb D * (lu_transfer v 0 1+lu_transfer u 0 1) =
      C (u.prod*v.prod) * (X^(2*m)*expand F 2 (Y-Z)) := by
    rw [map_sub,map_mul]
    unfold aa at *
    linear_combination -du+dv -C u.prod*(X^(2*m)-expand F 2 Y)*h1 +
      C v.prod*(X^(2*m)-expand F 2 Z)*h2
  have hc := (isUnit_iff_ne_zero.mpr hu.ne).map C
  have hp := (isUnit_iff_ne_zero.mpr (mul_ne_zero hu.prod hv.prod)).map C
  have hne := mul_ne_zero (C_ne_zero.mpr hu.ne) (rb_mon hu.mon).ne_zero
  rw [← mul_dvd_mul_iff_left hne,he,hp.dvd_mul_left,
    show C c * rb D * X^(2*m-1)=C c * (X^(2*m)*expand F 2 D) by
      rw [rb,mul_assoc,mul_right_comm X,←pow_succ',Nat.sub_add_cancel (by omega)],
    hc.mul_left_dvd,mul_dvd_mul_iff_left (pow_ne_zero _ X_ne_zero)]
  exact ⟨dvd_down hu.mon.ne_zero (by rw [natDegree_expand];omega) (dvd_refl _),subst2_div⟩

theorem decomp (h : Low Y m) (hd : D.Monic) (hD : D.natDegree=m-1) (hm : 0 < m) :
    ∃ a, Y=liftP D (Y%D) a := by
  let a := Y.coeff (m-1)
  let P := Y-C a*D
  have hp : Low P (m-1) := by
    intro j hj
    rw [show P=_ from rfl,coeff_sub,coeff_C_mul]
    by_cases he : j=m-1
    · rw [he,show D.coeff (m-1)=1 by rw [← hD];exact hd,mul_one]
      exact sub_self _
    · rw [h j (by omega),coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j),mul_zero,sub_zero]
  have hl : P.degree < D.degree := by
    rw [degree_eq_natDegree hd.ne_zero,hD]
    exact (degree_lt_iff_coeff_zero _ _).mpr hp
  have he := (LUFrac.div_unique hd.ne_zero (show Y=D*C a+P by unfold P;ring) hl).2
  exact ⟨a,by rw [liftP,he];unfold P;ring⟩

theorem lift_single (hm : D.Monic) (hp : P.degree < D.degree) (hq : Q.degree < D.degree)
    (e : liftP D P a=liftP D Q b) : P=Q ∧ a=b := by
  have h : D ∣ P-Q := by
    refine ⟨C b-C a,?_⟩
    unfold liftP at e
    linear_combination e
  have he := short_eq hm.ne_zero hp hq h
  subst Q
  simp only [liftP,add_right_inj] at e
  exact ⟨rfl,C_injective (mul_right_cancel₀ hm.ne_zero e)⟩

theorem red_fit (hn : 2 ≤ m) (hd : D.Monic) (hD : D.natDegree=m-1) (hp : P.degree < D.degree)
    (h : fit m K D P a b) : Reduced m K D P := by
  refine ⟨hd,by omega,by omega,hp,?_⟩
  obtain ⟨T,hT⟩ := (dvd_mul_left D X).trans h
  refine ⟨T-C b*(X^m-P)+C a*(P+C b*D),?_⟩
  unfold liftP at hT
  unfold N
  linear_combination hT


theorem low_lift (h : Reduced m K D P) (hd : D.natDegree=m-1) (a : F) :
    Low (liftP D P a) m := by
  have hpos := h.pos.trans h.small
  have hl := h.low
  rw [degree_eq_natDegree h.monic.ne_zero,hd] at hl
  have hp := (degree_lt_iff_coeff_zero _ _).mp hl
  intro j hj
  rw [liftP,coeff_add,coeff_C_mul,hp j (by omega),
    coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j),mul_zero,add_zero]

theorem recip {A R T : F[X]} (hK : K ≠ 0) (hd : R ∣ A*T-C K) (hf : Free R T n) :
    Free R A n := by
  intro i j hij f g h1 h2 hv
  obtain ⟨r,hr⟩ := hv
  obtain ⟨s,hs⟩ := hd
  have hh : R ∣ C K*g-T*f := by
    refine ⟨-(r*T+s*g),?_⟩
    linear_combination -T*hr-g*hs
  obtain ⟨he,h⟩ := hf j i (by omega) _ _ (by
    intro l hl;rw [coeff_C_mul,h2 l hl,mul_zero]) h1 hh
  exact ⟨h,(mul_eq_zero.mp he).resolve_left (C_ne_zero.mpr hK)⟩

theorem aa_low (hm : 0 < m) (hd : D.Monic) (hD : D.natDegree=m-1) (hy : Low Y m) :
    Low (aa m Y-X*rb D) (2*m-1) := by
  have h : Low (X^m-X*D) m := by
    intro j hj
    rw [coeff_sub,coeff_X_pow,mul_comm X D]
    cases j with
    | zero => omega
    | succ j =>
      rw [coeff_mul_X]
      split
      · rw [show D.coeff j=1 by rw [show j=D.natDegree by omega];exact hd,sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : D.natDegree < j),sub_self]
  have e : aa m Y-X*rb D = expand F 2 (X^m-X*D-Y) := by
    rw [aa,rb,map_sub,map_sub,map_pow,map_mul,expand_X,←pow_mul]
    ring
  rw [e]
  exact exp_low (by intro j hj;rw [coeff_sub,h j hj,hy j hj,sub_self])

theorem straight (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) (hd : D.Monic) (hD : D.natDegree=m-1)
    (hy : Low Y m) (hf : Free (rb D) (aa m Y) (2*m-1)) :
    LUFrac.Straight (2*m) (aa m Y) (rb D) := by
  let R := rb D
  let A := aa m Y
  let j := 2*m-2
  have hdg : R.natDegree = j+1 := by
    rw [show j+1=2*m-1 by unfold j;omega]
    exact natDegree_eq_of_degree_eq_some (rb_degree hd hD (by omega))
  have ht : R.coeff (j+1) = 1 := by rw [← hdg];exact rb_mon hd
  have H : Rel R A (j+2) 0 R 0 := ⟨low_of_deg (by omega),by intro _ _; simp,by simp⟩
  have H' : Rel R A (j+1) 1 (A-X*R) 1 := by
    refine ⟨(aa_low (by omega) hd hD hy).mono (by unfold j;omega),by
      intro i hi; simp [coeff_one,show i ≠ 0 by omega],?_⟩
    rw [mul_one,sub_right_comm,sub_self,zero_sub,dvd_neg]
    exact dvd_mul_left _ _
  have hs : Sign (2*m+1) R ∧ Sign (2*m) A := by
    constructor
    · simp [Sign,R,rb,pow_succ,pow_mul,even_subst]
    · rw [Sign,show A=aa m Y from rfl,aa,sub_comp,pow_comp,X_comp,even_subst,neg_pow,
        (even_iff_two_dvd.mpr (dvd_mul_right 2 m)).neg_one_pow,one_mul,one_mul]
  have hlen : j+1+0=2*m-1 := by unfold j;omega
  obtain ⟨w,z,hl,hw,hz,hb,hp⟩ := LUShift.divide h2 hs hf j 0 hlen R 0 (A-X*R) 1 H H'
    (by rw [ht];simp) (by simp)
  apply (lu_linear_fraction ..).mpr
  refine ⟨w++[1],z,by simp [hl];unfold j;omega,?_,hz,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with e|e
    · exact hw x e
    · exact (List.mem_singleton.mp e).symm ▸ one_ne_zero
  · rw [(LUFrac.step ..).1,hb,hp,map_one,one_mul,mul_comm R]
    exact add_sub_cancel _ _
  · rw [(LUFrac.step ..).2,hb]

theorem from_straight (hm : 2 ≤ m) (hc : c ≠ 0) (hd : D.Monic) (hD : D.natDegree=m-1)
    (hy : Low Y m) (he : Y.eval 0 ≠ 0) (hs : LUFrac.Straight (2*m) (aa m Y) (rb D)) :
    ∃ u, Col m u c D Y := by
  have hu := hs.scale 1 (-Y.eval 0*c) one_ne_zero (mul_ne_zero (neg_ne_zero.mpr he) hc)
  rw [map_one,one_mul] at hu
  obtain ⟨u,z,hl,h0,hz,ha,hb⟩ := (lu_linear_fraction ..).mp hu
  have hv := congrArg (eval 0) ha
  rw [eval_mul,eval_C,(LUJac.zero_diag u (by rw [hl,even_iff_two_dvd];simp)).1,
    mul_one,aa_eval (by omega)] at hv
  have hprod : z*u.prod=1 := by
    have e := congrArg (fun f : F[X] => f.coeff (2*m)) ha
    dsimp only [aa] at e
    rw [coeff_C_mul,coeff_sub,coeff_X_pow,if_pos rfl,exp_low hy _ (by omega),sub_zero,
      ←hl,(top u).1] at e
    exact e
  refine ⟨u,hl,h0,hc,hd,hD,hy,?_,?_⟩
  · apply mul_left_cancel₀ (C_ne_zero.mpr hz)
    rw [ha,←mul_assoc,←map_mul,hprod,map_one,one_mul]
  · rw [←hv,map_mul,mul_assoc] at hb
    exact mul_left_cancel₀ (C_ne_zero.mpr hz) hb

theorem get_col (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) (hc : c ≠ 0) (hk : K ≠ 0)
    (h : Reduced m K D P) (hd : D.natDegree=m-1)
    (he : fit m K D P a b) (hv : viable (m-1) D P b) :
    ∃ u, Col m u c D (liftP D P a) := by
  have h0 : (liftP D P a).eval 0 ≠ 0 := by
    have hh := fit_value (by omega) he
    intro e
    rw [e,neg_zero,zero_mul] at hh
    exact hk hh.symm
  have hf : Free (rb D) (expand F 2 (liftP D P b)) (2*m-1) := by
    rw [show 2*m-1=2*(m-1)+1 by omega];exact hv
  exact from_straight hm hc h.monic hd (low_lift h hd _) h0
    (straight h2 hm h.monic hd (low_lift h hd _) (recip hk ((rb_dvd h.monic _ _ _ _).mpr he) hf))


variable [Fintype F]

def Relates (m : ℕ) (w : List F × List F) (t : Point F) :=
  let K := t.2.1
  let H := t.2.2.1
  let p := t.2.2.2
  Reduced m K H.1 H.2 ∧ fit m K H.1 H.2 p.1 p.2 ∧
  Col m w.1 t.1 H.1 (liftP H.1 H.2 p.1) ∧
  Col m w.2 (-t.1) H.1 (liftP H.1 H.2 p.2)

theorem point_of_twin (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) (h : Twin (2*m) (u,v)) :
    ∃ t ∈ space F m true, Relates m (u,v) t := by
  obtain ⟨h1,h2',h3,h4⟩ := edge_match (by simp) (by omega) h
  have hz : ∀ x ∈ u++v, x ≠ 0 := h.2.2.2.1
  obtain ⟨hu,hv⟩ := List.forall_mem_append.mp hz
  obtain ⟨c,D,Y,hy⟩ := col_exists (u:=u) h2 (by omega) h.1 hu
  have hb : lu_transfer v 1 0 = C (-c)*rb D := by rw [h3,hy.bot,map_neg,neg_mul]
  obtain ⟨Z,hz⟩ := col_of_bot (u:=v) h2 h.2.1 hv (neg_ne_zero.mpr hy.ne) hy.mon hy.deg hb
  let K := (-(u.prod*v.prod))⁻¹
  have hp : -(u.prod*v.prod) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hy.prod hz.prod)
  have hk : K ≠ 0 := inv_ne_zero hp
  have hf := (diag_iff (K:=K) (by omega) hy hz (mul_inv_cancel₀ hp)).mp h1
  have hw := (off_iff (by omega) hy hz h1 h2').mp h4
  let P := Y%D
  have eq : Z%D=P := mod_eq_of_dvd_sub (dvd_sub_comm.mp hw)
  obtain ⟨a,ha⟩ := decomp hy.low hy.mon hy.deg (by omega)
  obtain ⟨b,hb⟩ := decomp hz.low hy.mon hy.deg (by omega)
  rw [eq] at hb
  have he : fit m K D P a b := by rw [fit,←hb,show liftP D P a=Y from ha.symm];exact hf
  have hr := red_fit hm hy.mon hy.deg (EuclideanDomain.mod_lt _ hy.mon.ne_zero) he
  refine ⟨⟨c,⟨K,⟨(D,P),(a,b)⟩⟩⟩,?_,hr,he,?_,?_⟩
  · exact mem_product.mpr ⟨mem_erase.mpr ⟨hy.ne,mem_univ _⟩,mem_sigma.mpr
      ⟨mem_erase.mpr ⟨hk,mem_univ _⟩,mem_sigma.mpr ⟨mem_pool.mpr hr,mem_filter.mpr ⟨mem_univ _,he⟩⟩⟩⟩
  · change Col m u c D (liftP D P a)
    rw [show liftP D P a=Y from ha.symm]
    exact hy
  · change Col m v (-c) D (liftP D P b)
    rwa [←hb]

theorem twin_of_point (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) {t : Point F} (h : t ∈ space F m false) :
    ∃ w, Twin (2*m) w ∧ Relates m w t := by
  rcases t with ⟨c,⟨K,⟨⟨D,P⟩,a,b⟩⟩⟩
  simp only [space,reduceCtorEq,if_false,mem_product,mem_erase,mem_univ,and_true,mem_sigma,
    LURed.safe,mem_filter,mem_pool,goodPairs,pairs,true_and] at h
  obtain ⟨hc,hK,⟨hr,hd,_⟩,he,ha,hb⟩ := h
  have he' := swap_fit (by omega) he
  obtain ⟨u,hu⟩ := get_col h2 hm hc hK hr hd he hb
  obtain ⟨v,hv⟩ := get_col h2 hm (neg_ne_zero.mpr hc) hK hr hd he' ha
  have hk : -(u.prod*v.prod)*K=1 := by
    rw [← fit_value (by omega) he]
    linear_combination v.prod*(-(liftP D P b).eval 0)*(hu.val (by omega)) + hv.val (by omega)
  have h1 := (diag_iff (by omega) hu hv hk).mpr he
  have h2' := (diag_iff (by omega) hv hu (show -(v.prod*u.prod)*K=1 by rwa [mul_comm v.prod])).mpr he'
  have h4 := (off_iff (by omega) hu hv h1 h2').mpr
    (show D ∣ liftP D P a - liftP D P b from ⟨C a-C b,by unfold liftP;ring⟩)
  exact ⟨(u,v),match_twin (by simp) hu.len hv.len hu.nz hv.nz
    ⟨h1,h2',by rw [hv.bot,hu.bot,map_neg,neg_mul],h4⟩,hr,he,hu,hv⟩

theorem rel_single (hm : 2 ≤ m) {w : List F × List F} {s t : Point F}
    (h : Relates m w s) (g : Relates m w t) : s=t := by
  rcases s with ⟨c,⟨K,⟨⟨D,P⟩,a,b⟩⟩⟩
  rcases t with ⟨d,⟨L,⟨⟨E,Q⟩,a',b'⟩⟩⟩
  dsimp only [Relates] at h g
  obtain ⟨hr,he,hu,hv⟩ := h
  obtain ⟨gr,ge,gu,gv⟩ := g
  obtain ⟨rfl,rfl,h1⟩ := hu.single gu
  obtain ⟨rfl,rfl⟩ := lift_single hr.monic hr.low gr.low h1
  have hb := (lift_single hr.monic hr.low hr.low (hv.single gv).2.2).2
  subst b'
  have hK := (fit_value (by omega) he).symm.trans (fit_value (by omega) ge)
  subst L
  rfl

theorem twin_bound (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) :
    (space F m false).card ≤ Nat.card {w : List F × List F // Twin (2*m) w} ∧
    Nat.card {w : List F × List F // Twin (2*m) w} ≤ (space F m true).card := by
  let T := {w : List F × List F // Twin (2*m) w}
  have up (w : T) : ∃ t : space F m true, Relates m w.val t.val := by
    obtain ⟨t,ht,h⟩ := point_of_twin (u:=w.val.1) (v:=w.val.2) h2 hm w.property
    exact ⟨⟨t,ht⟩,h⟩
  choose f hf using up
  have hi : Function.Injective f := by
    intro w w' e
    have h := hf w
    rw [e] at h
    exact Subtype.ext (Prod.ext (h.2.2.1.unique (hf w').2.2.1 (by omega))
      (h.2.2.2.unique (hf w').2.2.2 (by omega)))
  letI : Finite T := Finite.of_injective f hi
  have lo (t : space F m false) : ∃ w : T, Relates m w.val t.val := by
    obtain ⟨w,hw,h⟩ := twin_of_point h2 hm t.property
    exact ⟨⟨w,hw⟩,h⟩
  choose g hg using lo
  have hj : Function.Injective g := by
    intro s t e
    have h := hg s
    rw [e] at h
    exact Subtype.ext (rel_single hm h (hg t))
  have ht (b : Bool) : Nat.card (space F m b) = (space F m b).card :=
    by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [←ht,←ht]
  exact ⟨Nat.card_le_card_of_injective g hj,Nat.card_le_card_of_injective f hi⟩


end
end LUWide

theorem lu_edge_lift_matching_bounds {F : Type} [Field F] [Fintype F] {m : ℕ}
    (h2 : (2:F) ≠ 0) (hm : 2 ≤ m) :
    (LURed.space F m false).card ≤ Nat.card {w : List F × List F // LUWide.Twin (2*m) w} ∧
    Nat.card {w : List F × List F // LUWide.Twin (2*m) w} ≤ (LURed.space F m true).card := by
  exact LUWide.twin_bound h2 hm
