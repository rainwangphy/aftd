import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightCarrierRows
import AFTD.Kb.Physics.SpringChainTightReflectedPhase
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.SpringChainShiftedWeightBounds
import AFTD.Kb.Physics.SpringChainLocalPhaseIncrement
import AFTD.Kb.Physics.SpringChainRepairedWeightComparison
import AFTD.Kb.Physics.CradleSlowPhaseEnergy
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainOddQuadratureComparison
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainTwoGridQuadraticStability
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.SpringChainNormalizedCarrierRows
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.Tcs.Potential
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tight_shifted_weights

Topic: classical_mechanics   Node: a8deb4b3f5a4

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

Let n≥10⁵⁰ and take the tight central quadratic reference. Write X=u/(n/100) and let Y be nonnegative, agreeing with X where Y≥10⁻²⁵. Suppose the energy with nonnegative weights w on Y² is at most R times the spectral energy on X² for degree ≤n/2, R≥1. For zⱼ=d₀²wⱼ/(10¹³R) one has nzⱼ≤1 where Y≤10⁻²⁵, and zⱼ≤d₀²V.pⱼ elsewhere.
-/

section
open Finset
set_option maxHeartbeats 2600000
namespace CradleShortStep
open Real

lemma potential {x y : ℝ} (p : 0 ≤ y-x) (s : y-x ≤ 1/4) :
    sin (2*y)-sin (2*x) ≤ 4*(y-x)*cos x^2-(y-x)/2 := by
  let h := y-x
  have ph : 0 ≤ h := p
  have sh : h ≤ 1/4 := s
  have a := le_sin_mul (show 0 ≤ 2*h/π by positivity)
    (by rw [div_le_iff₀ pi_pos];linarith only [pi_gt_three,sh])
  rw [show π/2*(2*h/π)=h by field_simp] at a
  have b : h/2 ≤ sin h := (show h/2 ≤ 2*h/π by
    rw [le_div_iff₀ pi_pos];linarith only [mul_le_mul_of_nonneg_right pi_lt_four.le ph]).trans a
  have e : sin (2*y)-sin (2*x)=2*sin h*cos (2*x+h) := by
    rw [show 2*y=(2*x+h)+h by unfold h;ring,show sin (2*x)=sin ((2*x+h)-h) by rw [add_sub_cancel_right]]
    rw [sin_add (2*x+h) h,sin_sub (2*x+h) h];ring
  have c := (abs_le.mp (abs_cos_sub_cos_le (2*x+h) (2*x))).2
  rw [add_sub_cancel_left,abs_of_nonneg ph,cos_two_mul] at c
  have l : cos (2*x+h) ≤ 2*cos x^2-3/4 := by linarith
  have t : sin h ≤ h := sin_le ph
  rw [e]
  change _ ≤ 4*h*cos x^2-h/2
  linarith only [mul_le_mul_of_nonneg_left l (show 0 ≤ sin h by linarith),
    mul_le_mul_of_nonneg_right t (sq_nonneg (cos x)),b,ph]
end CradleShortStep

theorem cradle_variable_step_energy {N : ℕ} {t : ℝ} (pt : 0 ≤ t) (st : t ≤ 1/16)
    (θ : ℕ → ℝ) (z : θ 0=0)
    (step : ∀ j < N, t/200 ≤ θ (j+1)-θ j ∧ θ (j+1)-θ j ≤ 4*t) :
    (N:ℝ)/10^7 ≤ ∑ j ∈ range N, Real.cos (θ j)^2 := by
  by_cases h : 2000 ≤ (N:ℝ)*t
  · have p : 0 < t := pt.lt_of_ne (by intro e;rw [←e,mul_zero] at h;linarith)
    let F := fun j : ℕ => Real.sin (2*θ j)
    have m (j : ℕ) (hj : j ∈ range N) :
        F (j+1)-F j + t/400 ≤ 16*t*Real.cos (θ j)^2 := by
      obtain ⟨l,u⟩ := step j (mem_range.mp hj)
      have a := CradleShortStep.potential (x:=θ j) (y:=θ (j+1)) (by linarith) (by linarith)
      unfold F
      linarith only [a,l,mul_le_mul_of_nonneg_right u (sq_nonneg (Real.cos (θ j)))]
    have sm := sum_le_sum m
    rw [sum_add_distrib,sum_range_sub F,sum_const,card_range,nsmul_eq_mul,←mul_sum] at sm
    have x : -1 ≤ F N := Real.neg_one_le_sin _
    have y : F 0 ≤ 1 := Real.sin_le_one _
    apply le_of_mul_le_mul_left _ (show 0 < 16*t by positivity)
    linarith only [sm,x,y,h]
  by_cases ne : N=0
  · simp [ne]
  have d (i : ℕ) (hi : i ≤ N) : |θ i| ≤ 4*t*i := by
    induction i with
    | zero => simp [z]
    | succ i ih =>
      have b := step i hi
      have a := abs_le.mp (ih (by omega))
      push_cast
      rw [abs_le]
      constructor <;> linarith
  let k := N/1000000+1
  have sk : k ≤ N := by unfold k;omega
  have b (j : ℕ) (hj : j ∈ range k) : (1:ℝ)/4 ≤ Real.cos (θ j)^2 := by
    have m := mem_range.mp hj
    have l : 1000000*(j:ℝ) ≤ N := by
      exact_mod_cast (show 1000000*j ≤ N by unfold k at m;omega)
    have f : |θ j| ≤ 1/2 := by
      linarith only [d j (by omega),mul_le_mul_of_nonneg_right l pt,h]
    have s := Real.abs_cos_sub_cos_le (θ j) 0
    rw [Real.cos_zero,sub_zero] at s
    nlinarith [(abs_le.mp s).1]
  have u := (sum_le_sum b).trans (sum_le_sum_of_subset_of_nonneg (range_mono sk)
    (fun _ _ _ => sq_nonneg _))
  rw [sum_const,card_range,nsmul_eq_mul] at u
  have k' : (N:ℝ) ≤ 1000000*k := by
    exact_mod_cast (show N ≤ 1000000*k by unfold k;omega)
  linarith [Nat.cast_nonneg (α:=ℝ) N]
end

section
open Finset CradleSegment
set_option maxHeartbeats 4400000
set_option maxRecDepth 4000
theorem spring_chain_tight_sample_bound {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    {x w R : ℝ} (px : 0 ≤ x) (pw : 0 ≤ w) (pr : 1 ≤ R)
    (test : ∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      w*(p.eval (x^2))^2 ≤ R*(∑ j, V.p j*(p.eval (u j^2))^2)) :
    (x ≤ (n:ℝ)/100/10^25 → (n:ℝ)*(d 0^2*w) ≤ 10^12*R) ∧
    ∀ j, x=u j → w ≤ 2*R*V.p j := by
  have pn' : 10^21 ≤ n := by omega
  have np : 10^50 ≤ (n:ℝ) := by exact_mod_cast pn
  have nr : 0 < (n:ℝ) := by linarith
  have pd := f.pos 0 (by omega)
  have hx := CradleLowPick.square u0 mono
  obtain ⟨p,U,T,dp,vp,row⟩ := CradleTightBank.raw pn' pb sb c g f hx.injective u0 V
  let i : Fin (n+1) := ⟨n/2+1,by omega⟩
  have A : CradleTest.Basis V p := ⟨hx.injective,dp,vp⟩
  let m := fun i : Fin (n+1) => d i.val^2
  let H := CradleHalf.size m p i (x^2)
  have nn : 0 ≤ H := sum_nonneg fun j _ => mul_nonneg (V.hm _).le (sq_nonneg _)
  have lim : w*H ≤ R := by
    obtain ⟨q,dq,eq,nq,_⟩ := CradleHalf.gram A i (x^2)
    have deg : 2*q.natDegree ≤ n := by
      rcases dq with e|a
      · simp [e]
      change _ < n/2+1 at a
      omega
    have r := test q deg
    change q.eval (x^2)=H at eq
    change (∑ j, V.p j*(q.eval (u j^2))^2)=H at nq
    rw [eq,nq] at r
    rcases nn.eq_or_lt with e|h
    · rw [←e,mul_zero];linarith
    apply le_of_mul_le_mul_right _ h
    linarith only [r]
  constructor
  swap
  · intro j eq
    have mm (a : Fin (n+1)) : d a.rev.val^2=d a.val^2 := by
      rw [Fin.val_rev,show n+1-(a.val+1)=n-a.val by omega,f.rev _ (by omega)]
    have km (a : Fin n) : edge b d a.rev.val^2=edge b d a.val^2 := by
      rw [Fin.val_rev,show n-(a.val+1)=n-1-a.val by omega,CradleSegment.rev_edge c g f _ a.isLt]
    have s : 1/2 ≤ V.p j*H := by
      unfold H
      rw [eq]
      exact (CradleBoth.column A hx mm km (i:=i) rfl j).1
    linarith only [mul_le_mul_of_nonneg_left s pw,mul_le_mul_of_nonneg_left lim (V.pp j).le]
  intro bound
  let L := (n:ℝ)/100
  let y := x/L
  have lp : 0<L := by unfold L;positivity
  have py : 0 ≤ y := div_nonneg px lp.le
  have sy : y ≤ 1/10^25 := (div_le_iff₀ lp).mpr (by unfold L;linarith)
  let a := fun j => L/(2*b (2*j+1))
  let θ := fun k => ∑ j ∈ range k, 2*Real.arcsin (a j*y)
  let N := n/2+1
  have hn : N ≤ n := by unfold N;omega
  have step (j : ℕ) (hj : j<N) : y/200 ≤ θ (j+1)-θ j ∧ θ (j+1)-θ j ≤ 4*y := by
    obtain ⟨l,r⟩ := (spring_chain_tight_reflected_phase pn' pb sb c g).1 j (by omega)
    change 1/400 ≤ a j at l
    change a j ≤ 1 at r
    have h1 := mul_le_mul_of_nonneg_right l py
    have h2 := mul_le_mul_of_nonneg_right r py
    obtain ⟨z,t⟩ := CradleLocal.asin_diff (x:=0) (y:=a j*y) (t:=1/2) le_rfl
      (by positivity) (by linarith) le_rfl
    rw [Real.arcsin_zero] at z t
    unfold θ
    rw [sum_range_succ]
    constructor <;> linarith only [z,t,h1,h2,py]
  have s := cradle_variable_step_energy py (by linarith) θ (by simp [θ]) step
  let F := fun k : ℕ => if h : k<n then (⟨k,by omega⟩ : Fin (n+1)) else 0
  have fe (k : ℕ) (hk : k ∈ range N) : (F k).val=k := by
    unfold F; rw [dif_pos ((mem_range.mp hk).trans_le hn)]
  let D := fun j : Fin (n+1) => m j*((p j).eval (x^2))^2
  have cmp (k : ℕ) (hk : k ∈ range N) :
      d 0^2 * Real.cos (θ k)^2 ≤ 400*D (F k)+2*(1/10^8)^2*d 0^2 := by
    let j : Fin n := ⟨k,(mem_range.mp hk).trans_le hn⟩
    have val : F k=j.castSucc := Fin.ext (fe k hk)
    obtain ⟨_,_,e,_,approx,_⟩ := row j
    have h := approx y (by rw [abs_of_nonneg py];linarith)
    rw [abs_of_nonneg py] at h
    have er : |(U k).eval y-Real.cos (θ k)| ≤ 1/10^8 := by
      apply (le_add_of_nonneg_right (abs_nonneg _)).trans
      apply h.trans
      linarith only [sy,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^50) np]
    let r := Real.sqrt (b (2*k+1)/b 1)
    have eq : (U k).eval y=r*(1/d 0)*d k*(p j.castSucc).eval (x^2) := by
      have ep := (e y).1
      rw [show (n:ℝ)/100*y=x by change L*(x/L)=x;field_simp] at ep
      exact ep
    have rs : r^2 ≤ 200 := by
      have pa := c.p (2*k+1) (by omega) (by have := j.isLt; dsimp [j] at this; omega)
      have p1 := c.p 1 (by omega) (by omega)
      rw [show r^2 = b (2*k+1)/b 1 from Real.sq_sqrt (by positivity),div_le_iff₀ p1]
      have t := mem_range.mp hk
      linarith only [(CradleTight.bonds pn' pb sb c g (2*k+1) (by omega) (by omega)).2.1,
        (CradleTight.bonds pn' pb sb c g 1 (by omega) (by omega)).1]
    have v : d 0^2*((U k).eval y)^2 = r^2*D (F k) := by
      rw [val,eq]
      unfold D m
      change _ = r^2*(d k^2*_)
      field_simp
    have b1 := pow_le_pow_left₀ (abs_nonneg _) er 2
    rw [sq_abs] at b1
    have dd : 0 ≤ D (F k) := mul_nonneg (V.hm _).le (sq_nonneg _)
    linarith only [v,mul_le_mul_of_nonneg_right rs dd,
      mul_le_mul_of_nonneg_left b1 (sq_nonneg (d 0)),
      mul_nonneg (sq_nonneg (d 0)) (sq_nonneg (2*(U k).eval y-Real.cos (θ k)))]
  have fsub : (range N).image F ⊆ CradleTest.lower i := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [Fin.lt_def,fe _ hk];exact mem_range.mp hk⟩
  have finj : Set.InjOn F (range N : Set ℕ) := by
    intro j hj k hk e
    exact (fe j hj).symm.trans ((congrArg Fin.val e).trans (fe k hk))
  have l : (∑ k ∈ range N, D (F k)) ≤ H := by
    rw [←sum_image finj]
    exact sum_le_sum_of_subset_of_nonneg fsub (fun j _ _ => mul_nonneg (V.hm _).le (sq_nonneg _))
  have t := sum_le_sum cmp
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at t
  have n2 : (n:ℝ) ≤ 2*N := by exact_mod_cast (show n ≤ 2*N by unfold N;omega)
  have h : (n:ℝ)*d 0^2 ≤ 10^12*H := by
    linarith only [mul_le_mul_of_nonneg_right n2 (sq_nonneg (d 0)),l,t,nn,
      mul_le_mul_of_nonneg_left s (sq_nonneg (d 0)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (sq_nonneg (d 0))]
  linarith only [mul_le_mul_of_nonneg_right h pw,lim]
end

open Finset CradleSegment
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500

theorem spring_chain_tight_shifted_weights {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    {Y w : Fin (n+1) → ℝ} (py : ∀ j, 0 ≤ Y j) (pw : ∀ j, 0 ≤ w j)
    {R : ℝ} (pr : 1 ≤ R) :
    let X := fun j => u j/((n:ℝ)/100)
    let z : Fin (n+1) → ℝ := fun j => d 0^2*w j/(10^13*R)
    (∀ j, 1/10^25 ≤ Y j → Y j=X j) →
    (∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      (∑ j, w j*(p.eval (Y j^2))^2) ≤ R*(∑ j, V.p j*(p.eval (X j^2))^2)) →
    (∀ j, Y j ≤ 1/10^25 → (n:ℝ)*z j ≤ 1) ∧
    (∀ j, 1/10^25 ≤ Y j → Y j=X j ∧ z j ≤ d 0^2*V.p j) := by
  intro X z fixed mom
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  let L := (n:ℝ)/100
  have lp : 0<L := by unfold L;positivity
  have test (j) (p : Polynomial ℝ) (dp : 2*p.natDegree ≤ n) :
      w j*(p.eval ((L*Y j)^2))^2 ≤ R*(∑ h, V.p h*(p.eval (u h^2))^2) := by
    let q := p.comp (Polynomial.C (L^2)*Polynomial.X)
    have dq : 2*q.natDegree ≤ n := by
      have a : (Polynomial.C (L^2)*Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      have b : q.natDegree ≤ p.natDegree*1 := Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul le_rfl a)
      omega
    have e (t : ℝ) : q.eval (t^2)=p.eval ((L*t)^2) := by
      unfold q
      rw [CradlePrepared.rescale,mul_pow L t]
    have a := mom q dq
    have h := single_le_sum (f:=fun k => w k*(q.eval (Y k^2))^2)
      (fun k _ => mul_nonneg (pw _) (sq_nonneg _)) (mem_univ j)
    have s := h.trans a
    have eq (k) : L*X k=u k := by change L*(u k/L)=u k;field_simp
    simp_rw [e,eq] at s
    exact s
  have bound (j) := spring_chain_tight_sample_bound pn pb sb c g f mono u0 V
    (mul_nonneg lp.le (py j)) (pw j) pr (test j)
  have rp : 0 < R := by linarith
  constructor
  · intro j hj
    have a := (bound j).1 (by change L*Y j ≤ L/10^25;linarith only [mul_le_mul_of_nonneg_left hj lp.le])
    unfold z
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  intro j hj
  have a := (bound j).2 j (by rw [fixed j hj];change L*(u j/L)=u j;field_simp)
  refine ⟨fixed j hj,?_⟩
  unfold z
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left a (sq_nonneg (d 0)),
    mul_nonneg (mul_nonneg (sq_nonneg (d 0)) (V.pp j).le) rp.le]
