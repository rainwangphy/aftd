import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainModerateCompletion
import AFTD.Kb.Physics.SpringChainRepairedDeepGrid
import AFTD.Kb.Physics.SpringChainDeepSignedProjection
import AFTD.Kb.Physics.SpringChainDeepBandLogBound
import AFTD.Kb.Physics.SpringChainOneScaleComponentBound
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SpringChainQuadraticBandPolynomials
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.SpringChainSpectralPhaseBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_tuned_low_rounding

Topic: classical_mechanics   Node: 493e11f73e0e

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Choose the largest dyadic level allowed by the deep trial. Round the deep grid, complete the moderate band and apply the logarithmic bound at that level. The deep signed projection and the two moderate changes control the same evaluation kernel. Use the one-scale component estimate and rescale.

Let n≥10¹⁴, B≥16 and u be the increasing frequencies from zero of the quadratic chain. Suppose A=q+√2 for an integer q≥10⁹⁰, sπ=A∑1/b₂ⱼ₊₁, 100G=sB, n≥10³⁰A, f=su satisfies CradleLowPick.Ref and f≤2nsB. Then there is a strictly increasing v from zero within 4 of f, unchanged above 3nsB/5 and on the prescribed parity lattice at all other positive labels. It has symmetric spectral data at v² with masses and stiffnesses after a single common positive rescaling each within factor 1+10⁸⁰/A of the corresponding reference component at scale s.
-/

open Finset Polynomial CradleScale CradleLowPick
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
namespace CradleJoin
open CradleCuts hiding P
variable {n : ℕ} {A S t G R s : ℝ} {f X Y : Vec n}

lemma level (pa : 0 < A) (ps : 0 < S) (ns : S ≤ 2*n) (big : 10^30*A ≤ (n:ℝ)) :
    ∃ (L : ℕ) (t : ℝ), (10^30*A)^2*2^L ≤ (n:ℝ)^2 ∧ 0 < t ∧
      t^2=2^(L+1)/S^2 ∧ 1 ≤ 2*10^30*A*t := by
  have pos : 0 < (10^30*A)^2 := by positivity
  have n2 : 1 ≤ (n:ℝ)^2/(10^30*A)^2 := (one_le_div pos).mpr
    (pow_le_pow_left₀ (by positivity) big _)
  obtain ⟨L,l,u⟩ := exists_nat_pow_near n2 (by norm_num : (1:ℝ)<2)
  let t := Real.sqrt ((2:ℝ)^(L+1)/S^2)
  have pt : 0 < t := by unfold t; positivity
  have t2 : t^2=2^(L+1)/S^2 := Real.sq_sqrt (by positivity)
  refine ⟨L,t,by rw [mul_comm];exact (le_div_iff₀ pos).mp l,pt,t2,?_⟩
  have d := (div_lt_iff₀ pos).mp u
  have e := (eq_div_iff (sq_pos_of_pos ps).ne').mp t2
  rw [←e] at d
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ps)
  linarith only [pow_le_pow_left₀ ps.le ns 2,d]

lemma indices (ref : Ref f s G) (rad : R=n*100*G) (fx : ∀ j, R*X j=f j)
    (j) : (j.val:ℝ)/10 ≤ n*X j ∧ n*X j ≤ 200000*j.val := by
  have p := gp ref
  have e : (n:ℝ)*100*G*X j=f j := by rw [←rad,fx]
  have h := CradleLowPick.above ref 0 j (Fin.zero_le j)
  simp only [ref.zero,Fin.val_zero,Nat.cast_zero,sub_zero] at h
  constructor
  · apply le_of_mul_le_mul_left _ p
    by_cases b : j ∈ band f G
    · have c := below ref 0 j (Fin.zero_le j) b
      simp only [ref.zero,Fin.val_zero,Nat.cast_zero,sub_zero] at c
      linarith only [c,e]
    have u := not_le.mp (mt (inb _ _ _).mpr b)
    have z : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    linarith only [e,u,mul_le_mul_of_nonneg_right z p.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) p.le]
  apply le_of_mul_le_mul_left _ p
  linarith only [e,h]

lemma shift (pa : 0 < A) (np : 0 < (n:ℝ)) (ag : A ≤ 800*G)
    (rad : R=n*100*G) (fx : ∀ j, R*X j=f j) (pr : 0 < R)
    (w : Near f (fun j => R*Y j)) (j) : |Y j-X j| ≤ 100*(1/A)/n := by
  have d : R*|Y j-X j| ≤ 4 := by rw [←abs_of_pos pr,←abs_mul,mul_sub,fx];exact w j
  rw [rad] at d
  rw [le_div_iff₀ np,mul_one_div,le_div_iff₀ pa]
  linarith only [d,mul_le_mul_of_nonneg_right ag (mul_nonneg np.le (abs_nonneg (Y j-X j)))]

lemma cost {m k : ℝ} (pa : 0 < A) (pg : 0 < G) (pt : 0 < t)
    (ag : A ≤ 800*G) (top : 1 ≤ 2*10^30*A*t) (pm : 0 < m) (bk : k ≤ 4*m) :
    (10^9/G)^4*k ≤ (10^76/A)^2*t^2*m := by
  have small : 10^9/G ≤ 10^12/A := by
    rw [div_le_div_iff₀ pg pa]
    linarith
  have bound : 2*(10^9/G)^2 ≤ 10^76/A*t := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) small 2)
      (by norm_num : (0:ℝ) ≤ 2)).trans
    field_simp
    linarith only [top]
  have b := pow_le_pow_left₀ (by positivity) bound 2
  linarith only [mul_le_mul_of_nonneg_right b pm.le,
    mul_le_mul_of_nonneg_left bk (show 0 ≤ (10^9/G)^4 by positivity)]

lemma poly_eq (hx : StrictMono X) (x0 : X 0=0) (p q : ℝ[X])
    (dp : p.natDegree ≤ n) (dq : q.natDegree ≤ n)
    (e : ∀ j, p.eval (X j^2)=q.eval (X j^2)) : p=q := by
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ (square x0 hx).injective.injOn _ _
    (fun i _ => e i)
  · rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dp)
  rw [card_univ,Fintype.card_fin]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le dq)

lemma factor {a b u v : ℝ} (pv : 0 < v) (pu : 0 < u) (ab : a ≤ b)
    (h : u ≤ a*v ∧ v ≤ a*u) : u ≤ b*v ∧ v ≤ b*u :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right ab pv.le),h.2.trans (mul_le_mul_of_nonneg_right ab pu.le)⟩

end CradleJoin

theorem spring_chain_tuned_low_rounding {n : ℕ} {B : ℝ}
    {b d : ℕ → ℝ} (pn : 10^14 ≤ n) (pb : 16 ≤ B)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b)
    (profile : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mu : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    {A s G : ℝ} (q : ℤ) (pq : 10^90 ≤ q) (tune : A=q+Real.sqrt 2)
    (mult : s*Real.pi=A*(∑ l ∈ Finset.range n, 1/b (2*l+1)))
    (ref : CradleLowPick.Ref (fun j => s*u j) s G)
    (ge : 100*G=s*B) (big : 10^30*A ≤ (n:ℝ))
    (ub : ∀ j, s*u j ≤ 2*n*s*B) :
    let f := fun j => s*u j
    let R := (n:ℝ)*100*G
    let factor := 1+10^80/A
    ∃ (v M : Fin (n+1) → ℝ) (K : Fin n → ℝ)
      (W : CradleCuts.Spectral (fun i => v i^2) M K) (z : ℝ),
      0 < z ∧ v 0=0 ∧ StrictMono v ∧ CradleLowPick.Near f v ∧
      (∀ j, 3*R/5 < f j → v j=f j) ∧
      (∀ j, j ≠ 0 → f j ≤ 3*R/5 → ∃ l : ℤ, v j=(j.val:ℝ)+2*(l:ℝ)) ∧
      (∀ i, M i.rev=M i) ∧ (∀ i, K i.rev=K i) ∧
      (∀ i, d i.val^2 ≤ factor*(M i/z) ∧ M i/z ≤ factor*d i.val^2) ∧
      (∀ i, (s*CradleSegment.edge b d i.val)^2 ≤ factor*(K i/z) ∧
        K i/z ≤ factor*(s*CradleSegment.edge b d i.val)^2) := by
  intro f R factor
  have p1 : 1 ≤ n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast p1
  have bp : 0 < B := by linarith
  have lp : 0 < (n:ℝ)*B := by positivity
  have sp : 0 < s := by linarith only [ref.ps]
  have pr : 0 < R := by have := gp ref;unfold R;positivity
  have rad : R=(n:ℝ)*B*s := by unfold R;linarith only [congrArg (fun a => (n:ℝ)*a) ge]
  have qr : (10:ℝ)^90 ≤ q := by exact_mod_cast pq
  have pa : 10^90 ≤ A := by linarith only [tune,qr,Real.sqrt_nonneg 2]
  have ap : 0 < A := by linarith
  let S := ∑ j ∈ Finset.range n, 2*((n:ℝ)*B/(2*b (2*j+1)))
  let a := fun j => (n:ℝ)*B/(2*b (2*j+1))
  have ha := (spring_chain_quadratic_reflected_phase p1 pb c g).1
  have l := cradle_arcsine_slope_control a ha n le_rfl
  have ps := l.1
  have hs := l.2.1
  change (n:ℝ)/2 ≤ CradleSlope.slope a n 0 at ps
  change CradleSlope.slope a n 0 ≤ 2*n at hs
  rw [CradleSlope.zero] at ps hs
  change (n:ℝ)/2 ≤ S at ps
  change S ≤ 2*n at hs
  have spos : 0 < S := by linarith
  have dS : S=(n:ℝ)*B*(∑ j ∈ Finset.range n, 1/b (2*j+1)) := by
    unfold S
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have ang : A*S=Real.pi*R := by
    rw [dS,rad];linear_combination -((n:ℝ)*B)*mult
  have ag : A ≤ 800*G := by
    apply le_of_mul_le_mul_left _ np
    have z := mul_le_mul_of_nonneg_right Real.pi_lt_four.le pr.le
    unfold R at ang z
    linarith only [mul_le_mul_of_nonneg_left ps ap.le,z,ang]
  have pg : 10^10 ≤ G := by linarith only [ag,pa]
  have gp' := gp ref
  have large : 10^10*(n:ℝ) ≤ R := by unfold R;linarith only [mul_le_mul_of_nonneg_left pg np.le,np]
  let X := fun j => u j/((n:ℝ)*B)
  let α := 1/((n:ℝ)*B)
  have xp : 0 < α := by unfold α;positivity
  have xa : α*((n:ℝ)*B)=1 := one_div_mul_cancel lp.ne'
  have xm : StrictMono X := fun i j hij => (div_lt_div_iff_of_pos_right lp).mpr (mu hij)
  have x0 : X 0=0 := by simp [X,u0]
  have fx (j) : R*X j=f j := by rw [rad];unfold X f;field_simp
  have index := CradleJoin.indices ref (R:=R) rfl fx
  have nv : ∃ U : CradleCuts.Spectral (fun i => X i^2) (fun i => d i.val^2)
      (fun i => (α*CradleSegment.edge b d i.val)^2), U.p=V.p ∧ U.v=V.v := by
    have xe : X=(fun i => α*u i) := funext fun i => by unfold X α;ring
    rw [xe,show (fun i : Fin n => (α*CradleSegment.edge b d i.val)^2)=
      (fun i => α^2*CradleSegment.edge b d i.val^2) by funext i;rw [mul_pow]]
    exact spring_chain_dilated_spectral_data V α xp
  obtain ⟨U,weights,values⟩ := nv
  obtain ⟨p,dp,vp⟩ := CradleScale.rows U
  have row (i j) : (p i).eval (X j^2)=V.v i j := (vp i j).trans (by rw [values])
  obtain ⟨L,t,hL,pt,t2,top⟩ := CradleJoin.level ap spos hs big
  have tg : 1 ≤ 10^36*t*G := by
    linarith only [top,mul_le_mul_of_nonneg_right ag pt.le,mul_pos gp' pt]
  obtain ⟨H,lo,hi⟩ : ∃ H : ℕ, n+1 ≤ 2^H ∧ 2^H ≤ 2*(n+1) := by
    obtain ⟨h,h1,h2⟩ := exists_nat_pow_near (show 1 ≤ n+1 by omega) (by decide : 1 < (2:ℕ))
    exact ⟨h+1,h2.le,by rw [pow_succ];omega⟩
  let T := R/(10^15*A)
  have cut : T ≤ 3*R/5 := by
    rw [show T=R/(10^15*A) from rfl,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right pa pr.le,pr]
  obtain ⟨Y,m,k,W,w,pw,y0,my,near,stop,latt,mm,kk,scale,en,rep⟩ :=
    spring_chain_repaired_deep_grid (by omega) pb c g profile mu u0 V q (by linarith) tune mult
      ref pg pr rfl rad ang (fun _ => rfl) U
  have low (j) (hj : X j ≤ 1) : (n:ℝ)*(d 0^2*U.p j) ≤ 64 := by
    rw [weights]
    exact (spring_chain_quadratic_low_weight_bounds p1 pb c g profile mu u0 V j
      ((div_le_one lp).mp hj)).2
  obtain ⟨Z,M,K,F,r,D,rr,z0,mz,nz,same,high,rnd,hm,hk,sc,energy,zw,yw,size,ker⟩ :=
    spring_chain_moderate_completion p1 pb c g profile xp xa U W x0 xm y0 my mm kk pw scale en
      pr pg rfl fx (fun j => (index j).1) low ref lo hi pt tg cut near stop p dp vp
  have deep (j) (hj : f j ≤ T) : X j ≤ 1/(10^15*A) := by
    apply le_of_mul_le_mul_left _ pr
    rw [fx,mul_one_div]
    exact hj
  have moved (j) (hj : Y j≠X j) :
      X j ≤ 1 ∧ Y j ≤ 1 ∧ |Y j-X j| ≤ 100*(1/A)/n ∧ (j.val:ℝ) ≤ 10^20*n*t := by
    have dj : f j ≤ T := le_of_not_gt fun h => hj (stop j h)
    have geom := CradleFinish.geometry p1 pr large fx (fun j => (index j).1) y0 near j
    have a := geom.2.2.1 (dj.trans cut)
    refine ⟨a.1,a.2,CradleJoin.shift ap np ag rfl fx pr near j,?_⟩
    have sm : X j ≤ 10^18*t := by
      apply (deep _ dj).trans
      rw [div_le_iff₀ (by positivity)]
      linarith only [top]
    linarith only [(index j).1,mul_le_mul_of_nonneg_left sm np.le,mul_pos np pt]
  have band (j) : X j ≤ 8 ∧ |Z j-X j| ≤ 100*(1/A)/n ∧ 0 ≤ Z j ∧
      ((1/2 ≤ X j ∧ Z j=X j) ∨ (X j ≤ 1 ∧ Z j ≤ 1)) := by
    have geom := CradleFinish.geometry p1 pr large fx (fun j => (index j).1) z0 nz j
    refine ⟨?_,CradleJoin.shift ap np ag rfl fx pr nz j,by simpa only [z0] using mz.monotone (Fin.zero_le j),?_⟩
    · apply le_of_mul_le_mul_left _ pr
      rw [fx,rad];unfold f;linarith only [ub j,mul_pos lp sp]
    rcases le_or_gt (f j) (3*R/5) with b|b
    · exact Or.inr (geom.2.2.1 b)
    exact Or.inl ⟨geom.2.2.2 b,high j b⟩
  let δ := 10^76/A
  let η := 10^9/G
  have pd : 0 < δ := by unfold δ;positivity
  have pe : 0 < η := by unfold η;positivity
  have ed : η ≤ δ := by unfold η δ;rw [div_le_div_iff₀ gp' ap];linarith only [ag,gp']
  have sd : δ ≤ 1/200 := by unfold δ;rw [div_le_iff₀ ap];linarith
  obtain ⟨Q,dQ,vQ⟩ := CradleScale.rows F
  have input (i : Fin n) (hi : 2*i.succ.val ≤ n) :
      |Real.log ((p i.succ).eval (-(t^2))/(Q i.succ).eval (-(t^2)))| ≤ δ ∧
      |proj (fun j => Z j^2) (fun j => r*F.p j) (p i.succ) (D i.succ)| ≤ δ := by
    obtain ⟨_,dd,_,_,diff⟩ := ker i
    constructor
    · have wt (j) : d 0^2*V.p j/16 ≤ d 0^2*r*F.p j ∧ d 0^2*r*F.p j ≤ 16*(d 0^2*V.p j) := by
        have a := zw j
        rw [weights] at a
        constructor <;> linarith only [mul_le_mul_of_nonneg_left a.1 (sq_nonneg (d 0)),
          mul_le_mul_of_nonneg_left a.2 (sq_nonneg (d 0))]
      have log := spring_chain_deep_band_log_bound pn pb c g profile mu u0 mz z0 V F i.succ
        (by simp) hi q (by omega) L (d 0^2*r) (mul_pos (pow_pos (profile.pos _ (by omega)) _) rr) wt
      dsimp only at log
      rw [←tune] at log
      have cap := log hL index band
      have fix : ∀ (j), A*X j ≤ 1/10^15 → Z j=Y j := by
        intro j hj
        apply same
        rw [←fx,show T=R/(10^15*A) from rfl,le_div_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left hj pr.le]
      specialize cap (by
        intro B h k l a hh hl pa ua ha val meet
        obtain ⟨sig,v,p1,p2,p3,p4,p5⟩ := rep B h k l a hh hl pa ua ha val meet
        refine ⟨sig,v,p1,p2,p3,p4,fun j hj => ?_⟩
        rw [fix _ ((mul_le_mul_of_nonneg_left (meet j hj).2.2 ap.le).trans ha)]
        exact p5 _ hj)
      obtain ⟨P,dP,eP,cmp⟩ := cap
      have e : P=p i.succ := CradleJoin.poly_eq xm x0 P (p i.succ)
        (dP.trans (by omega)) ((dp _).trans (by omega)) (fun j => (eP j).trans (row _ _).symm)
      have y := cmp (Q i.succ) (dQ _) (vQ _)
      rw [e] at y
      rw [t2]
      exact y.trans (by unfold δ;rw [mul_one_div];exact div_le_div_of_nonneg_right (by norm_num) ap.le)
    have refY (j) : w*W.p j ≤ 16*V.p j := by rw [←weights];exact (yw j).2
    have b := spring_chain_deep_signed_projection p1 pb c g profile mu u0 my y0 V W i.succ
      (by simp) hi dp dd pt (one_div_pos.mpr ap).le pw refY
      (fun y py uy => size y py uy _) row moved
    have v := (abs_le.mp (diff hi))
    have u := abs_le.mp b
    have bound : 2*10^58/G+10^40*(1/A) ≤ δ := by
      unfold δ;rw [mul_one_div,←le_sub_iff_add_le,←sub_div,div_le_div_iff₀ gp' ap]
      linarith only [gp',ag]
    rw [abs_le]
    constructor <;> linarith only [u.1,u.2,v.1,v.2,bound]
  have rm (i : Fin (n+1)) : d i.rev.val^2 = d i.val^2 := by
    rw [Fin.val_rev,show n+1-(i.val+1)=n-i.val by omega,profile.rev _ (by omega)]
  have rk (i : Fin n) : (α*CradleSegment.edge b d i.rev.val)^2 = (α*CradleSegment.edge b d i.val)^2 := by
    rw [Fin.val_rev,show n-(i.val+1)=n-1-i.val by omega,CradleSegment.rev_edge c g profile _ i.isLt]
  obtain ⟨lb,kb,_⟩ := spring_chain_quadratic_band_polynomials p1 pb c g profile xp xa
    (square x0 xm).injective U dp vp
  obtain ⟨mass,spring⟩ := spring_chain_one_scale_component_bound U F (by simp [x0]) (by simp [z0])
    (fun _ => sq_nonneg _) rm hm rk hk dp vp dQ vQ pt rr pe.le ed sd sc energy (D:=fun i => D i.succ)
    (by
      intro i hi
      obtain ⟨ne,dd,re,small,_⟩ := ker i
      have rel := CradleJoin.cost ap gp' pt ag top (U.hm i.succ)
        ((kb i).2.trans (by linarith only [(lb i.succ).1]))
      exact ⟨ne.ne',dd,re,small,rel,input i hi⟩)
  have cmp : (1+80*δ)*(1+2*η) ≤ factor := by
    have v : 1+100*δ ≤ factor := by
      unfold factor δ
      rw [←mul_div_assoc]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) ap.le)
    linarith only [v,mul_le_mul_of_nonneg_right ed pd.le,mul_le_mul_of_nonneg_left sd pd.le,
      ed,pd]
  obtain ⟨F',_,_⟩ := spring_chain_dilated_spectral_data F R pr
  refine ⟨fun j => R*Z j,M,fun i => R^2*K i,F',r,rr,by simp [z0],
    fun _ _ a => mul_lt_mul_of_pos_left (mz a) pr,nz,fun j hj => by dsimp only;rw [high _ hj,fx],
    ?_,hm,fun i => by dsimp only;rw [hk],?_,?_⟩
  · intro j ne hj
    rcases le_or_gt (f j) T with l|l
    · dsimp only;rw [same _ l];exact latt _ l
    exact rnd j ne l hj
  · intro i
    exact CradleJoin.factor (div_pos (F.hm i) rr) (U.hm i)
      ((le_mul_of_one_le_right (by positivity : 0 ≤ 1+80*δ) (by linarith : 1 ≤ 1+2*η)).trans cmp) (mass i)
  intro i
  have ef : R*α=s := by rw [rad,mul_right_comm];unfold α;field_simp
  have eq : (s*CradleSegment.edge b d i.val)^2=R^2*(α*CradleSegment.edge b d i.val)^2 := by
    rw [←mul_pow,←mul_assoc,ef]
  have h := CradleJoin.factor (div_pos (F.hk i) rr) (U.hk i) cmp (spring i)
  dsimp only
  rw [eq,mul_div_assoc]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h.1 (sq_nonneg R),
    mul_le_mul_of_nonneg_left h.2 (sq_nonneg R)]
