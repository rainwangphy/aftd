import AFTD.Prelude
import AFTD.Kb.Physics.CradleQuadraticWavePhase
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticGapLower
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_quadratic_phase_quantization

Topic: classical_mechanics   Node: 83e5dd2cb434

Provenance: helper lemma. OP-3551. AFTD campaign on the low-frequency part of the inverse design in arXiv:2008.01685. Quantization is needed to approximate the rounding phases on short intervals for arbitrary lengths.

Let n≥10¹¹ and B≥16. Suppose b,d satisfy CradleSegment.Chain (2n) b, Flat n B b and Profile n b d. For free chain spectral data with masses dᵢ² and springs edge(b,d,i)² take strictly increasing nonnegative frequencies u starting from zero. For every j with uⱼ≤nB/10¹¹, the discrepancy between ∑_{0≤i<n} 2 arcsin(uⱼ/(2 b₂ᵢ₊₁)) and πj is at most 10⁸(1/n+uⱼ/(nB)).
-/

namespace CradleCount
open Finset Polynomial Real CradleScale CradleSegment
open CradleCuts hiding P
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {b d : Seq} {B : ℝ} {u x m : Vec n} {k : Fin n → ℝ}
    {p : Fin (n+1) → ℝ[X]}

def H (m : Vec n) (p : Fin (n+1) → ℝ[X]) := ∑ j, C (m j)*p j
def P (b : Seq) (k : ℕ) (U : ℝ) := ∑ i ∈ range k, 2*arcsin (U/(2*b (2*i+1)))
def err (n : ℕ) (B U : ℝ) := 1000000*(1/(n:ℝ)+U/((n:ℝ)*B))

theorem lagrange {g : ℝ[X]} (hx : StrictMono x) (dg : g.natDegree ≤ n)
    (a : 0<g.eval (x 0)) (z : ∀ j, j≠0 → g.eval (x j)=0)
    (i : Fin n) (t : ℝ) (lo : x i.castSucc<t) (hi : t<x i.succ) :
    0 < (-1:ℝ)^i.val*g.eval t := by
  have d : g.degree < (univ : Finset (Fin (n+1))).card :=
    by
      rw [card_univ,Fintype.card_fin]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dg)
  have rep : (∑ j, g.eval (x j)*(Lagrange.basis univ x j).eval t) = g.eval t := by
    have w := congrArg (Polynomial.eval t) (Lagrange.eq_interpolate hx.injective.injOn d).symm
    simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C] using w
  rw [sum_eq_single_of_mem 0 (mem_univ _) (fun j _ h => by rw [z j h,zero_mul])] at rep
  rw [←rep,mul_left_comm]
  apply mul_pos a
  let S := (univ : Finset (Fin (n+1))).erase 0
  have card : (S.filter (fun j => j ≤ i.castSucc)).card=i.val := by
    have ep : (S.filter (fun j => j ≤ i.castSucc))=(Iic i.castSucc).erase 0 := by
      ext j;simp [S]
    rw [ep,card_erase_of_mem (mem_Iic.mpr (Fin.zero_le _)),Fin.card_Iic,Fin.val_castSucc]
    omega
  rw [←card,←prod_const,prod_filter]
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
  unfold S
  rw [←prod_mul_distrib]
  apply prod_pos
  intro j hj
  have t1 := hx (Fin.pos_of_ne_zero (mem_erase.mp hj).1)
  have ip := inv_lt_zero'.mpr (sub_neg.mpr t1)
  split_ifs with h
  · have p := sub_pos.mpr ((hx.monotone h).trans_lt lo)
    rw [neg_one_mul];exact neg_pos.mpr (mul_neg_of_neg_of_pos ip p)
  have w : i.succ ≤ j := by
    rw [Fin.le_def,Fin.val_succ]
    rw [Fin.le_def,Fin.val_castSucc] at h
    omega
  rw [one_mul]
  exact mul_pos_of_neg_of_neg ip (sub_neg.mpr (hi.trans_le (hx.monotone w)))

theorem mass_id (V : Spectral x m k) (vp : ∀ i j, (p i).eval (x j)=V.v i j)
    (j) : (H m p).eval (x j)*V.p j = if (0 : Fin (n+1))=j then 1 else 0 := by
  have w := V.complete 0 j
  simpa only [H,eval_finsetSum,eval_mul,eval_C,vp,V.dc,one_mul] using w

theorem count {A : ℝ → ℝ} {D : ℝ → ℝ} (C : ℝ) (mono : StrictMono u)
    (u0 : u 0=0) (cont : Continuous A) (order : Monotone A) (a0 : A 0=0)
    (sin : ∀ j, u j≤C → |Real.sin (A (u j))| ≤ D (u j))
    (sz : ∀ j, u j≤C → D (u j)≤1/10)
    (cos : ∀ j : Fin (n+1), u j≤C → 0 < (-1:ℝ)^j.val*Real.cos (A (u j)))
    (cross : ∀ i : Fin n, ∀ t, u i.castSucc<t → t<u i.succ → u i.succ≤C →
      -1/2 ≤ (-1:ℝ)^i.val*Real.sin (A t))
    (j : Fin (n+1)) (low : u j ≤ C) :
    |A (u j)-π*j.val| ≤ 2*D (u j) := by
  induction j using Fin.induction with
  | zero =>
    have h := sin 0 low
    rw [u0,a0,sin_zero,abs_zero] at h
    simp only [u0,a0,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
    linarith
  | succ i ih =>
    have hi := mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    have li := hi.le.trans low
    have h := ih li
    rw [Fin.val_castSucc] at h
    let t := π*(i.val:ℝ)
    let w := t+π
    have y : π*(i.succ.val:ℝ)=w := by rw [Fin.val_succ];push_cast;unfold w t;ring
    have z : |A (u i.castSucc)-t| ≤ 1/5 := h.trans (by linarith only [sz _ li])
    have cj := cos i.succ low
    rw [Fin.val_succ,pow_succ,mul_neg_one,neg_mul] at cj
    have p0 : 3 < π := Real.pi_gt_three
    have start : w-π/2 ≤ A (u i.succ) := by
      by_contra! g
      have m : Real.cos (A (u i.succ)-(i.val:ℝ)*π) ≥ 0 := by
        apply Real.cos_nonneg_of_mem_Icc
        unfold w t at g;unfold t at z
        constructor <;> linarith only [g,p0,abs_le.mp z,order hi.le]
      rw [Real.cos_sub_nat_mul_pi] at m
      linarith only [m,cj]
    have stop : A (u i.succ) ≤ w+π/2 := by
      by_contra! g
      have ok : A (u i.castSucc)<w+π/2 := by
        unfold w
        linarith only [abs_le.mp z,p0]
      obtain ⟨s,hs,es⟩ := intermediate_value_Icc hi.le cont.continuousOn
        (show w+π/2 ∈ Set.Icc (A (u i.castSucc)) (A (u i.succ)) from ⟨ok.le,g.le⟩)
      have h1 : u i.castSucc<s := hs.1.lt_of_ne (by intro he;rw [←he] at es;exact ok.ne es)
      have h2 : s<u i.succ := hs.2.lt_of_ne (by intro he;rw [he] at es;exact g.ne es.symm)
      have r := cross i s h1 h2 low
      rw [←Real.sin_sub_nat_mul_pi,es,show w+π/2-(i.val:ℝ)*π=π/2+π by unfold w t;ring,
        Real.sin_add_pi,Real.sin_pi_div_two] at r
      norm_num at r
    rw [y]
    have bnd : |A (u i.succ)-w| ≤ π/2 := by rw [abs_le];constructor <;> linarith only [start,stop]
    have u1 := Real.mul_abs_le_abs_sin bnd
    rw [show w=(i.succ.val:ℝ)*π by rw [←y,mul_comm π],Real.sin_sub_nat_mul_pi,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,one_mul] at u1
    have v : 1/2 ≤ 2/π := by rw [le_div_iff₀ Real.pi_pos];linarith [Real.pi_lt_four]
    have m := (mul_le_mul_of_nonneg_right v (abs_nonneg _)).trans (u1.trans (sin _ low))
    rw [mul_comm _ π,y] at m
    linarith only [m]

theorem edges {U L a c : ℝ} (lp : 0<L) (up : 0≤U)
    (sa : L/2≤a) (ba : a ≤ 2*L) (sc : L/2 ≤ c) :
    0 ≤ U/a ∧ U/a ≤ 2*(U/L) ∧ 0 ≤ U*a/c^2 ∧ U*a/c^2 ≤ 8*(U/L) := by
  have ap : 0<a := by linarith
  have cp : 0<c := by linarith
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [←mul_div_assoc,div_le_div_iff₀ ap lp];nlinarith
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) lp]
  have y : a*L ≤ 8*c^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ)≤L/2) sc 2]
  linarith only [mul_le_mul_of_nonneg_left y up]

theorem compare {r t C S θ e a c : ℝ} (ne : 0 ≤ e) (se : e ≤ 1/20)
    (h : |r-cos θ|+|t-sin θ|≤e) (pa : 0 ≤ a) (sa : 4*a ≤ e)
    (pc : 0 ≤ c) (sc : 4*c ≤ e)
    (co : C=r-a*t) (si : S=t+c*C) :
    |C-cos θ|≤2*e ∧ |S-sin θ|≤2*e := by
  have y : |t| ≤ 2 := by
    linarith only [abs_le.mp (le_refl |t|),abs_sub_abs_le_abs_sub t (sin θ),
      abs_sin_le_one θ,h,se,abs_nonneg (r-cos θ)]
  have ab : |a*t| ≤ 2*a := by
    rw [abs_mul,abs_of_nonneg pa,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left y pa
  have z : |C-cos θ| ≤ 2*e := by
    rw [co,abs_le]
    constructor <;> linarith only [abs_le.mp ab,abs_le.mp (le_refl |r-cos θ|),h,
      abs_nonneg (t-sin θ),ne,sa]
  have w : |C| ≤ 2 := by
    linarith only [abs_sub_abs_le_abs_sub C (cos θ),abs_cos_le_one θ,z,se]
  have cd : |c*C| ≤ 2*c := by
    rw [abs_mul,abs_of_nonneg pc,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left w pc
  refine ⟨z,?_⟩
  rw [si,abs_le]
  constructor <;> linarith only [abs_le.mp cd,abs_le.mp (le_refl |t-sin θ|),h,
    abs_nonneg (r-cos θ),ne,sc]

theorem sign {C θ e : ℝ} (j : ℕ)
    (sig : 0 < (-1:ℝ)^j*C) (a : |C-cos θ| ≤ e)
    (b : |sin θ| ≤ e) (se : e ≤ 1/10) :
    0 < (-1:ℝ)^j*cos θ := by
  have v : |(-1:ℝ)^j| = 1 := by rw [abs_pow,abs_neg,abs_one,one_pow]
  have t : |(-1:ℝ)^j*C-(-1:ℝ)^j*cos θ| ≤ e := by rw [←mul_sub,abs_mul,v,one_mul];exact a
  by_contra! y
  have z : |(-1:ℝ)^j*cos θ| ≤ 1/10 := by
    rw [abs_of_nonpos y];linarith only [abs_le.mp t,y,se,sig]
  rw [abs_mul,v,one_mul] at z
  have v1 := pow_le_pow_left₀ (abs_nonneg _) (b.trans se) 2
  have v2 := pow_le_pow_left₀ (abs_nonneg _) z 2
  rw [sq_abs] at v1 v2
  linarith only [v1,v2,sin_sq_add_cos_sq θ]

def R (b d : Seq) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (U : ℝ) :=
  Real.sqrt (b (2*i.val+1)/b 1) * CradleOff.R d p (1/d 0) U i
def T (b d : Seq) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (U : ℝ) :=
  Real.sqrt (b (2*i.val+1)/b 1) * CradleOff.T 1 b d p (1/d 0) U i
def Z (b d : Seq) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (U : ℝ) :=
  Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*d (i.val+1)*b (2*i.val+2)/b (2*i.val+1)*
    (p i.succ).eval (U^2)
def S (b d : Seq) (p : Fin (n+1) → ℝ[X]) (i : Fin n) (U : ℝ) :=
  Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*U/edge b d i.val*
    (H (fun l => d l.val^2) p).eval (U^2)

structure Model (n : ℕ) (B : ℝ) (b d : Seq) (p : Fin (n+1) → ℝ[X]) : Prop where
  pn : 10^11 ≤ n
  pb : 16 ≤ B
  chain : Chain (2*n) b
  flat : Flat n B b
  pro : Profile n b d
  init : ∀ t, (p 0).eval t = 1
  flux : ∀ i : Fin n, ∀ t, t*CradleOff.total (fun l => d l.val^2) p i t =
    (edge b d i.val)^2*((p i.castSucc).eval t-(p i.succ).eval t)

variable (h : Model n B b d p) {i : Fin n}
include h

theorem facts (i : Fin n) :
    0<b (2*i.val+1) ∧ 0<b (2*i.val+2) ∧ 0<edge b d i.val ∧
    0<Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)*d (i.val+1)*b (2*i.val+2)/b (2*i.val+1) ∧
    0<Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)/edge b d i.val := by
  have t := h.chain.p 1 (by decide) (by have := i.isLt;omega)
  have x := h.chain.p (2*i.val+1) (by omega) (by omega)
  have y := h.chain.p (2*i.val+2) (by omega) (by omega)
  have w := h.pro.pos 0 (by omega)
  have z := h.pro.pos (i.val+1) i.isLt
  have g : 0<edge b d i.val := mul_pos (h.pro.pos _ i.isLt.le) x
  exact ⟨x,y,g,by positivity,by positivity⟩

theorem rel (last : i.val+1=n) (U : ℝ) :
    Z b d p i U=R b d p i U-U/b (2*i.val+1)*T b d p i U ∧
    S b d p i U=T b d p i U+U*b (2*i.val+1)/b (2*i.val+2)^2*Z b d p i U := by
  have prod : edge b d i.val=d (i.val+1)*b (2*i.val+2) := h.pro.adj _ i.isLt
  have prod' : edge b d i.val=d i.val*b (2*i.val+1) := rfl
  obtain ⟨a,c,e,_,_⟩ := facts h i
  have w := h.pro.pos 0 (by omega)
  have k := h.pro.pos (i.val+1) i.isLt
  have ep := h.pro.pos _ i.isLt.le
  have full : (H (fun l => d l.val^2) p).eval (U^2) =
      CradleOff.total (fun l => d l.val^2) p i (U^2) + d (i.val+1)^2*(p i.succ).eval (U^2) := by
    have a : pre i.castSucc=univ.erase i.succ := by
      ext j
      simp only [CradleScale.mem,mem_erase,mem_univ,and_true,Fin.le_def,Fin.val_castSucc,
        ne_eq,Fin.ext_iff,Fin.val_succ]
      omega
    simp only [H,eval_finsetSum,eval_mul,eval_C,CradleOff.total,a]
    rw [←sum_erase_add _ _ (mem_univ i.succ)]
    rfl
  constructor
  · have eq := h.flux i (U^2)
    have ev : d (i.val+1)*b (2*i.val+2)*(p i.succ).eval (U^2) =
        d i.val*b (2*i.val+1)*(p i.castSucc).eval (U^2)-
        U^2*CradleOff.total (fun l => d l.val^2) p i (U^2)/edge b d i.val := by
      rw [←prod,←prod',eq]
      field_simp;ring
    unfold Z R T CradleOff.R CradleOff.T
    linear_combination (norm:=(field_simp <;> ring))
      Real.sqrt (b (2*i.val+1)/b 1)*(1/d 0)/b (2*i.val+1)*ev
  unfold S T Z CradleOff.T
  rw [full,prod]
  field_simp <;> ring

theorem small {U : ℝ} (pu : 0≤U) (su : U≤(n:ℝ)*B/10^11) :
    0≤CradleCount.err n B U ∧ CradleCount.err n B U ≤ 1/20 ∧
      1000000*(U/((n:ℝ)*B))≤CradleCount.err n B U ∧ U≤(n:ℝ)*B := by
  have np : (10:ℝ)^11 ≤ n := by exact_mod_cast h.pn
  have np' : 0 < (n:ℝ) := by linarith
  have bp : 0 < B := by linarith only [h.pb]
  have l : 0 < (n:ℝ)*B := by positivity
  have a : U/((n:ℝ)*B)≤1/10^11 := by rw [div_le_iff₀ l];linarith
  have y : 1/(n:ℝ) ≤ 1/10^11 := one_div_le_one_div_of_le (by norm_num) np
  unfold CradleCount.err
  exact ⟨by positivity,by linarith,by linarith only [show 0 ≤ 1/(n:ℝ) by positivity],by linarith⟩

theorem wave (last : i.val+1=n) (U : ℝ) (pu : 0≤U) (su : U≤(n:ℝ)*B/10^11) :
    |Z b d p i U-cos (P b i.val U)| ≤ 2*CradleCount.err n B U ∧
    |S b d p i U-sin (P b i.val U)| ≤ 2*CradleCount.err n B U := by
  have pn : 1≤n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0<B := by linarith only [h.pb]
  have w := h.pro.pos 0 (by omega)
  have fl (i : Fin n) (t : ℝ) : t*CradleOff.total (fun l => d l.val^2) p i t =
      (1*edge b d i.val)^2*((p i.castSucc).eval t-(p i.succ).eval t) := by
    rw [one_mul,h.flux]
  obtain ⟨a,st,bd,up⟩ := small h pu su
  let r := CradleOff.R d p (1/d 0) U
  let t := CradleOff.T 1 b d p (1/d 0) U
  have i0 : r ⟨0,pn⟩=1 := by
    have y : (⟨0,pn⟩ : Fin n).castSucc=0 := rfl
    simp only [r,CradleOff.R,y,h.init,mul_one]
    change 1/d 0*d 0=1
    field_simp
  obtain ⟨t0,e,f⟩ := CradleOff.solve pn zero_lt_one h.chain h.pro fl (1/d 0) U
  have z : b 1*t ⟨0,pn⟩=U := by
    change b 1*t ⟨0,pn⟩=U/1*r ⟨0,pn⟩ at t0
    rwa [div_one,i0,mul_one] at t0
  simp only [div_one] at e f
  have wave := cradle_quadratic_wave_phase pn h.pb h.chain h.flat r t pu up i0 z e f i
  have ab := CradlePhase.range_a pn h.pb h.chain h.flat (2*i.val+1) (by omega) (by omega)
  have c := (CradlePhase.range_a pn h.pb h.chain h.flat (2*i.val+2) (by omega) (by omega)).1
  unfold CradlePhase.a at ab c
  have l : 0 < (n:ℝ)*B := by positivity
  rw [le_div_iff₀ l,div_le_iff₀ l] at ab
  rw [le_div_iff₀ l] at c
  obtain ⟨pa,sa,pc,sc⟩ := edges (a:=b (2*i.val+1)) (c:=b (2*i.val+2)) l pu
    (by linarith) ab.2 (by linarith)
  have v := rel h last U
  exact CradleCount.compare a st wave pa (by linarith only [pa,sa,bd])
    pc (by linarith only [pc,sc,bd]) v.1 v.2

theorem extra (last : i.val+1=n) (U : ℝ) (pu : 0≤U) (su : U≤(n:ℝ)*B/10^11) :
    |P b n U-P b i.val U| ≤ 8*CradleCount.err n B U := by
  have pn : 1≤n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0<B := by linarith only [h.pb]
  have l : 0 < (n:ℝ)*B := by positivity
  have ab := (CradlePhase.range_a pn h.pb h.chain h.flat (2*i.val+1) (by omega) (by omega)).1
  have t := h.chain.p (2*i.val+1) (by omega) (by omega)
  obtain ⟨a,_,bd,up⟩ := small h pu su
  unfold CradlePhase.a at ab
  rw [le_div_iff₀ l] at ab
  let x := U/(2*b (2*i.val+1))
  have z : 0 ≤ x := by unfold x;positivity
  have s : x≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have r : x ≤ U/((n:ℝ)*B) := div_le_div_of_nonneg_left pu l (by linarith)
  have w := Real.mul_abs_le_abs_sin (abs_le.mpr (Real.arcsin_mem_Icc x))
  rw [Real.sin_arcsin (by linarith) s,abs_of_nonneg z] at w
  have v : 1/2 ≤ 2/π := by rw [le_div_iff₀ Real.pi_pos];linarith [Real.pi_lt_four]
  have m := mul_le_mul_of_nonneg_right v (abs_nonneg (Real.arcsin x))
  have d : P b n U = P b i.val U+2*arcsin x := by
    rw [show P b n U=P b (i.val+1) U from congrArg (fun k => P b k U) last.symm]
    unfold P
    rw [sum_range_succ]
  rw [d,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [a,z,bd,r,m,w]

end
end CradleCount
open CradleSegment CradleCount Finset Real Polynomial
set_option maxHeartbeats 2400000

theorem spring_chain_quadratic_phase_quantization {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^11 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (low : u j ≤ (n:ℝ)*B/10^11) :
    |(∑ i ∈ Finset.range n, 2*Real.arcsin (u j/(2*b (2*i+1)))) -
      Real.pi*(j.val:ℝ)| ≤ 10^8*(1/(n:ℝ)+u j/((n:ℝ)*B)) := by
  have up (k) : 0≤u k := by simpa only [u0] using mono.monotone (Fin.zero_le k)
  have hx : StrictMono (fun i => u i^2) :=
    fun i j h => (sq_lt_sq₀ (up _) (up _)).mpr (mono h)
  obtain ⟨p,dp,vp⟩ := CradleScale.rows V
  obtain ⟨init,fl⟩ := CradleOff.exact_row V hx.injective dp vp
  have h : CradleCount.Model n B b d p := ⟨pn,pb,c,g,f,init,fl⟩
  let m := fun i : Fin (n+1) => d i.val^2
  let L : Fin n := ⟨n-1,by omega⟩
  have last : L.val+1=n := by change n-1+1=n;omega
  have endp : L.succ=Fin.last n := Fin.ext last
  let A := P b L.val
  let C := (n:ℝ)*B/10^11
  have cont : Continuous A := by
    unfold A P
    exact continuous_finsetSum _ (fun k _ =>
      continuous_const.mul (Real.continuous_arcsin.comp (continuous_id.div_const _)))
  have order : Monotone A := by
    intro a w h
    unfold A P
    refine sum_le_sum fun k hk => ?_
    have := mem_range.mp hk
    have q := c.p (2*k+1) (by omega) (by omega)
    exact mul_le_mul_of_nonneg_left (Real.monotone_arcsin
      (div_le_div_of_nonneg_right h (by positivity))) (by norm_num)
  have z : A 0=0 := by simp [A,P]
  have j0 : 0 < (H m p).eval (u 0^2) := by
    have v := mass_id V vp 0
    rw [if_pos rfl] at v
    exact pos_of_mul_pos_left (by rw [v];norm_num) (V.pp _).le
  have all (a) (na : a≠0) : (H m p).eval (u a^2)=0 := by
    have w := mass_id V vp a
    rw [if_neg (Ne.symm na)] at w
    exact (mul_eq_zero.mp w).resolve_right (V.pp a).ne'
  have dg : (H m p).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans ((dp _).trans (Nat.le_of_lt_succ i.isLt))
  have end0 (a) : CradleCount.S b d p L (u a)=0 := by
    by_cases y : a=0
    · simp [CradleCount.S,y,u0]
    unfold CradleCount.S
    rw [show (H (fun l => d l.val^2) p).eval (u a^2)=0 from all a y,mul_zero]
  have sinb (a) (ua : u a≤C) :
      |sin (A (u a))|≤2*CradleCount.err n B (u a) := by
    have le := (wave h last _ (up a) ua).2
    rwa [end0,zero_sub,abs_neg] at le
  have se (a) (ua : u a≤C) : 2*CradleCount.err n B (u a)≤1/10 := by
    linarith only [(small h (up a) ua).2.1]
  have cosb (a : Fin (n+1)) (ua : u a≤C) : 0 < (-1:ℝ)^a.val*cos (A (u a)) := by
    have w := (wave h last _ (up a) ua).1
    refine CradleCount.sign a.val ?_ w (sinb a ua) (se a ua)
    have y : V.v (Fin.last n) a = (-1:ℝ)^a.val := CradleWave.parity V hx a
    rw [Z,endp,vp,y,mul_left_comm,←sq]
    have id : ((-1:ℝ)^a.val)^2=1 := by rw [←pow_mul,mul_comm,pow_mul];norm_num
    rw [id,mul_one]
    exact (facts h L).2.2.2.1
  have cross (i : Fin n) (t) (lo : u i.castSucc<t) (hi : t<u i.succ) (si : u i.succ≤C) :
      -1/2 ≤ (-1:ℝ)^i.val*sin (A t) := by
    have pt := (up i.castSucc).trans_lt lo
    have mt : t ≤ C := hi.le.trans si
    have z := CradleCount.lagrange hx dg j0 all i (t^2)
      ((sq_lt_sq₀ (up _) pt.le).mpr lo) ((sq_lt_sq₀ pt.le (up _)).mpr hi)
    have y : 0 < (-1:ℝ)^i.val*CradleCount.S b d p L t := by
      unfold CradleCount.S
      exact (mul_pos (mul_pos (facts h L).2.2.2.2 pt) z).trans_eq (by unfold m;ring)
    have sb := (wave h last _ pt.le mt).2
    have c : |(-1:ℝ)^i.val*(CradleCount.S b d p L t-sin (A t))| ≤ 2*CradleCount.err n B t := by
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact sb
    linarith only [y,abs_le.mp c,(small h pt.le mt).2.1]
  have a := CradleCount.count (D:=fun t => 2*CradleCount.err n B t) C mono u0 cont order z
    sinb se cosb cross j low
  have z := extra h last _ (up j) low
  change |P b n (u j)-π*j.val| ≤ _
  refine (abs_sub_le _ (A (u j)) _).trans ?_
  unfold CradleCount.err at a z
  have s := (small h (up j) low).1
  unfold CradleCount.err at s
  unfold A at a ⊢
  linarith only [a,z,s]
