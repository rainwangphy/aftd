import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainNormalizedCarrierRows
import AFTD.Kb.Physics.SpringChainQuadraticPhaseQuantization
import AFTD.Kb.Physics.SpringChainQuadraticOffGridResponse
import AFTD.Kb.Physics.SpringChainReflectedDisplacement
import AFTD.Kb.Physics.CradleArcsinePrefixEnergy
import AFTD.Kb.Physics.SpringChainRoundedTrialCarriers
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainContrastLeIff
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.SpringChainContrast
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_shifted_trial_energy

Topic: classical_mechanics   Node: d09ae4e8b7b5

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use the arcsine prefix energy after phase quantization on the first N points. Transfer the old displacement to Y by the off-grid bound and the low-frequency weight lower bound. The uncorrected reflected residual vanishes on H and is O(e) off H. Split the carrier tail using the two available bounds in the normalized and rounded trial carrier statements.

In a quadratic chain with n≥10¹⁴ and B≥16 take normalized nodes Xⱼ=uⱼ/(nB), weights wⱼ=d₀²V.pⱼ and displacement polynomials p certified on X². Shift to Y, keeping zero and all points in H fixed. For 1≤i≤n/2 assume the stated prefix conditions X≤10⁻¹⁴ and Z≥1/(10²⁰N) through index N. On H assume X in [1/2,8], Z≤w/K. Elsewhere X,Y are in [0,1], the shift is at most 100e/n with 0≤e≤10⁻⁴⁰, and nw≥10⁻¹⁰. Suppose K≥1, Z is nonnegative and its total outside G and H is ≤10²⁰/K. At Y² with weights Z the squared norm of pᵢ is at least 10⁻⁶⁰. Off G its squared residual against the signed complementary polynomial is ≤10⁶⁰e²/K. Any polynomial bounded by 10¹² on [0,1] with old weighted squared norm ≤10¹⁶ on H has new squared norm off G at most 10⁶⁰/K.
-/

open Finset
set_option maxHeartbeats 3300000
set_option maxRecDepth 3200
namespace CradleE
open CradleSegment Polynomial
variable {n : ℕ} {B : ℝ} {b d : ℕ → ℝ} {u : Fin (n+1) → ℝ}

lemma off (pn : 1 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (p : Fin (n+1) → Polynomial ℝ) (dp : ∀ h, (p h).natDegree ≤ h.val)
    (Y : Fin (n+1) → ℝ) (y0 : Y 0=0) {e : ℝ} (pe : 0 ≤ e) :
    let L := (n:ℝ)*B
    let X := fun j => u j/L
    (∀ h j, (p h).eval (X j^2)=V.v h j) →
    ∀ j, X j ≤ 1 → 0 ≤ Y j → Y j ≤ 1 → |Y j-X j| ≤ 100*e/n →
      1/10^10 ≤ (n:ℝ)*(d 0^2*V.p j) →
      ∀ i : Fin (n+1), i.val < n → |(p i).eval (Y j^2)-V.v i j| ≤ 10^12*e := by
  intro L X vp
  have np : 0 < (n:ℝ) := by exact_mod_cast pn
  have bp : 0 < B := by linarith
  have lp : 0 < L := by unfold L;positivity
  have nn (j) : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  have hinj : Function.Injective (fun j => u j^2) :=
    (show StrictMono (fun j => u j^2) from fun i j h => (sq_lt_sq₀ (nn i) (nn j)).mpr (mono h)).injective
  let q := fun i => (p i).comp (C (1/L^2)*Polynomial.X)
  have deg (i) : (q i).natDegree ≤ i.val := by
    have z : (C (1/L^2)*Polynomial.X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (by simp)
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (dp i) z).trans (by simp))
  have val (i j) : (q i).eval (u j^2)=V.v i j := by
    unfold q
    rw [eval_comp,eval_mul,eval_C,eval_X,show 1/L^2*u j^2=X j^2 by unfold X;field_simp,vp]
  have ratio := CradleSegment.ratios pn (by linarith : 2 ≤ B) c g f 1 one_pos
  simp only [one_mul] at ratio
  have cmp := ((spring_chain_contrast_le_iff _ _ V.hm V.hk _).mp ratio).1
  intro j sx py sy shift low i si
  by_cases zj : j=0
  · subst j
    have xz : X 0=0 := by simp [X,u0]
    rw [y0,←vp,xz,sub_self,abs_zero]
    positivity
  have pj : 0 < u j := by simpa only [u0] using mono (Fin.pos_of_ne_zero zj)
  have b1 : u j^2 ≤ ((n:ℝ)*1*B)^2 := by
    rw [mul_one];exact pow_le_pow_left₀ pj.le ((div_le_one lp).mp sx) 2
  have b2 : (L*Y j)^2 ≤ ((n:ℝ)*1*B)^2 := by
    rw [mul_one];exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right lp.le sy) 2
  let a : Fin n := ⟨i.val,si⟩
  have aux := spring_chain_quadratic_off_grid_response pn pb one_pos c g f hinj
  rw [show (fun i : Fin n => (1*edge b d i.val)^2) = (fun i => edge b d i.val^2) by funext h;simp] at aux
  have resp := aux V (p:=q) deg val j
    (pow_pos pj 2) b1 _ b2 a
  have z : (q a.castSucc).eval ((L*Y j)^2)=(p i).eval (Y j^2) := by
    unfold q
    rw [eval_comp,eval_mul,eval_C,eval_X,show 1/L^2*(L*Y j)^2=Y j^2 by field_simp]
    rfl
  simp only [one_mul] at resp
  rw [z,Real.sqrt_sq pj.le,show a.castSucc=i by rfl] at resp
  let D := (p i).eval (Y j^2)-V.v i j
  have sq : ((n:ℝ)*V.p j)*B^2*(d i.val^2*D^2) ≤ 524288*(L*Y j-u j)^2 := by
    have q := V.pp j
    apply le_trans _ resp
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by positivity)
  have er : |L*Y j-u j| ≤ B*(100*e) := by
    rw [show L*Y j-u j=L*(Y j-X j) by unfold X;field_simp,abs_mul,abs_of_pos lp]
    apply (mul_le_mul_of_nonneg_left shift lp.le).trans
    unfold L
    field_simp
    exact le_rfl
  have small := pow_le_pow_left₀ (abs_nonneg _) er 2
  rw [sq_abs] at small
  have db : d 0^2 ≤ 2*d i.val^2 := by
    apply (cmp 0 i).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h : 2/B^2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have ww : 1/10^10 ≤ 2*((n:ℝ)*V.p j*d i.val^2) := by
    linarith only [low,mul_le_mul_of_nonneg_left db (mul_nonneg np.le (V.pp j).le)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply le_of_mul_le_mul_left _ (pow_pos bp 2)
  change B^2*D^2 ≤ _
  linarith only [sq,small,mul_le_mul_of_nonneg_right ww (show 0 ≤ B^2*D^2 by positivity),
    sq_nonneg (B*e)]

lemma core (pn : 10^14 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n) {N : ℕ} (pN : 1 ≤ N) (sN : N ≤ n)
    (Z Y : Fin (n+1) → ℝ) (pZ : ∀ j, 0 ≤ Z j)
    (old : ∀ j, |Y j-V.v i j| ≤ 1/10^5)
    (hz : ∀ j : Fin (n+1), j.val ≤ N →
      u j/((n:ℝ)*B) ≤ 1/10^14 ∧ 1/(10^20*(N:ℝ)) ≤ Z j) :
    1/10^60 ≤ ∑ j, Z j*(Y j)^2 := by
  have pn' : 10^11 ≤ n := by omega
  have n1 : 1 ≤ n := by omega
  have np : 10^14 ≤ (n:ℝ) := by exact_mod_cast pn
  have bp : 0 < B := by linarith
  let L := (n:ℝ)*B
  have lp : 0 < L := by unfold L;positivity
  have nn (j) : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  have hinj : Function.Injective (fun j => u j^2) :=
    (show StrictMono (fun j => u j^2) from fun i j h => (sq_lt_sq₀ (nn i) (nn j)).mpr (mono h)).injective
  obtain ⟨_,p,_,_,_,vp,row⟩ := spring_chain_normalized_carrier_rows pn' pb c g f hinj u0 V
  let F := fun j : ℕ => if h : j ≤ n then (⟨j,by omega⟩ : Fin (n+1)) else 0
  have fe (j : ℕ) (hj : j ≤ N) : (F j).val=j := by
    unfold F
    rw [dif_pos (hj.trans sN)]
  let a := fun j => L/(2*b (2*j+1))
  let x := fun j => u (F j)/L
  let P := fun h y => ∑ j ∈ range h, 2*Real.arcsin (a j*y)
  have ran (j) (hj : j ≤ N) : 0 ≤ x j ∧ x j ≤ 1/10^14 :=
    ⟨div_nonneg (nn _) lp.le,(hz (F j) (by rw [fe j hj];exact hj)).1⟩
  have z : x 0=0 := by
    unfold x
    rw [show F 0=0 by exact Fin.ext (fe _ (Nat.zero_le N)),u0,zero_div]
  have en : 1/(n:ℝ) ≤ 1/10^14 := one_div_le_one_div_of_le (by norm_num) np
  have phase (j) (hj : j ≤ N) : |P n (x j)-Real.pi*j| ≤ 1/1000 := by
    have l := (ran j hj).2
    have low : u (F j) ≤ (n:ℝ)*B/10^11 := by
      rw [le_div_iff₀ (by positivity)]
      unfold x at l
      rw [div_le_div_iff₀ lp (by positivity)] at l
      unfold L at l
      linarith [nn (F j)]
    have h := spring_chain_quadratic_phase_quantization pn' pb c g f mono u0 V (F j) low
    have eq : P n (x j) = ∑ k ∈ range n, 2*Real.arcsin (u (F j)/(2*b (2*k+1))) := by
      refine sum_congr rfl fun k _ => ?_
      have d : a k*x j = u (F j)/(2*b (2*k+1)) := by unfold a x;field_simp
      rw [d]
    rw [eq]
    rw [fe j hj] at h
    apply h.trans
    change 10^8*(1/(n:ℝ)+x j) ≤ _
    linarith
  have ha := (spring_chain_quadratic_reflected_phase n1 pb c g).1
  have ps : 0 < ∑ j ∈ range n, 2*a j := by
    exact sum_pos (fun j hj => by linarith [(ha j (mem_range.mp hj)).1]) ⟨0,mem_range.mpr n1⟩
  have base := cradle_arcsine_prefix_energy a ha i.val si x z
    (N:=N) (fun j hj => ⟨(ran j hj).1,(ran j hj).2.trans (by norm_num)⟩) ps phase
  let A := 10^20*(N:ℝ)
  have ap : 0 < A := by unfold A;positivity
  have each (j : ℕ) (hj : j ∈ range N) :
      Real.cos (P i.val (x j))^2 ≤ 2*A*(Z (F j)*Y (F j)^2)+2*(1/1000)^2 := by
    have h := (mem_range.mp hj).le
    have l := (ran j h).2
    have sy : |x j| ≤ 1 := by rw [abs_of_nonneg (ran j h).1];linarith
    let k : Fin n := ⟨i.val,by omega⟩
    have hw := ((row k).2.2.2.1 (x j) sy).2.1
    change |(p i).eval ((u (F j)/((n:ℝ)*B))^2)-Real.cos (P i.val (x j))| ≤
      4*(1000000*(1/(n:ℝ)+|x j|)) at hw
    rw [vp,abs_of_nonneg (ran j h).1] at hw
    have d := abs_sub_le (Y (F j)) (V.v i (F j)) (Real.cos (P i.val (x j)))
    have dif : |Y (F j)-Real.cos (P i.val (x j))| ≤ 1/1000 := by linarith [old (F j)]
    have a1 : 1/A ≤ Z (F j) := (hz _ (by rw [fe j h];exact h)).2
    rw [div_le_iff₀ ap] at a1
    have hh := pow_le_pow_left₀ (abs_nonneg _) dif 2
    rw [sq_abs] at hh
    linarith only [hh,mul_le_mul_of_nonneg_right a1 (sq_nonneg (Y (F j))),
      sq_nonneg (2*Y (F j)-Real.cos (P i.val (x j)))]
  have yr := base.trans (sum_le_sum each)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at yr
  have inj : Set.InjOn F (range N : Set ℕ) := by
    intro i hi j hj e
    exact (fe i (mem_range.mp hi).le).symm.trans ((congrArg Fin.val e).trans (fe j (mem_range.mp hj).le))
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ ((range N).image F))
    (fun j _ _ => mul_nonneg (pZ j) (sq_nonneg (Y j))))
  rw [sum_image inj]
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by positivity)
  unfold A at yr
  linarith only [yr,Nat.cast_nonneg (α:=ℝ) N]

end CradleE

theorem spring_chain_shifted_trial_energy {n N : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^14 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (pi : 1 ≤ i.val) (si : 2*i.val ≤ n)
    (p : Fin (n+1) → Polynomial ℝ) (dp : ∀ h, (p h).natDegree ≤ h.val)
    (Y Z : Fin (n+1) → ℝ) (y0 : Y 0=0) (pZ : ∀ j, 0 ≤ Z j)
    (G H : Finset (Fin (n+1))) {K e : ℝ} (pk : 1 ≤ K) (pe : 0 ≤ e) (se : e ≤ 1/10^40)
    (pN : 1 ≤ N) (sN : N ≤ n) :
    let X := fun j => u j/((n:ℝ)*B)
    let w := fun j => d 0^2*V.p j
    (∀ h j, (p h).eval (X j^2)=V.v h j) →
    (∀ j : Fin (n+1), j.val ≤ N → X j ≤ 1/10^14 ∧ 1/(10^20*(N:ℝ)) ≤ Z j) →
    (∀ j ∈ H, 1/2 ≤ X j ∧ X j ≤ 8 ∧ Y j=X j ∧ Z j ≤ w j/K) →
    (∀ j ∉ H, X j ≤ 1 ∧ 0 ≤ Y j ∧ Y j ≤ 1 ∧ |Y j-X j| ≤ 100*e/n ∧
      1/10^10 ≤ (n:ℝ)*w j) →
    (∑ j ∈ Gᶜ \ H, Z j) ≤ 10^20/K →
    1/10^60 ≤ (∑ j, Z j*((p i).eval (Y j^2))^2) ∧
    (∑ j ∈ Gᶜ, Z j*((p i).eval (Y j^2)-(-1:ℝ)^j.val*(p i.rev).eval (Y j^2))^2) ≤
      10^60*e^2/K ∧
    ∀ Q : Polynomial ℝ, (∀ y : ℝ, |y| ≤ 1 → |Q.eval (y^2)| ≤ 10^12) →
      (∑ j ∈ H, w j*(Q.eval (X j^2))^2) ≤ 10^16 →
        (∑ j ∈ Gᶜ, Z j*(Q.eval (Y j^2))^2) ≤ 10^60/K := by
  intro X w vp initb high low tail
  have n1 : 1 ≤ n := by omega
  have kp : 0 < K := by linarith
  have sm : StrictMono (fun j => u j^2) := by
    have nn (j) : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
    exact fun i j h => (sq_lt_sq₀ (nn i) (nn j)).mpr (mono h)
  have rev := spring_chain_reflected_displacement V sm
    (fun a => by rw [Fin.val_rev,show n+1-(a.val+1)=n-a.val by omega,f.rev a.val (by omega)])
    (fun a => by rw [Fin.val_rev,show n-(a.val+1)=n-1-a.val by omega,CradleSegment.rev_edge c g f a.val a.isLt]) i.rev
  simp only [Fin.rev_rev] at rev
  let P := fun h j => (p h).eval (Y j^2)
  have step (h : Fin (n+1)) (sh : h.val < n) (j : Fin (n+1)) :
      |P h j - V.v h j| ≤ 10^12*e := by
    by_cases hj : j ∈ H
    · unfold P
      rw [(high j hj).2.2.1,vp,sub_self,abs_zero]
      positivity
    obtain ⟨sx,py,sy,t,l⟩ := low j hj
    exact CradleE.off n1 pb c g f mono u0 V p dp Y y0 pe vp j sx py sy t l h sh
  have sub : Gᶜ ∩ H ⊆ Gᶜ := inter_subset_left
  have diff : Gᶜ \ (Gᶜ ∩ H) = Gᶜ \ H := by ext j; simp
  refine ⟨CradleE.core pn pb c g f mono u0 V i si pN sN Z (P i) pZ
    (fun j => (step i (by omega) j).trans (by linarith)) initb,?_,?_⟩
  · let D := fun j : Fin (n+1) => P i j-(-1:ℝ)^j.val*P i.rev j
    have ds (j) : D j ^ 2 ≤ (2*10^12*e)^2 := by
      have v := step i (by omega) j
      have t := step i.rev (by rw [Fin.val_rev];omega) j
      have r := abs_sub (P i j - V.v i j) ((-1:ℝ)^j.val*(P i.rev j - V.v i.rev j))
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at r
      have b : |D j| ≤ 2*10^12*e := by
        rw [show D j = P i j - V.v i j - (-1:ℝ)^j.val*(P i.rev j - V.v i.rev j) by
          unfold D;rw [rev j];ring]
        linarith
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) b 2
    change ∑ j ∈ Gᶜ, Z j*(D j)^2 ≤ _
    rw [←sum_sdiff sub,diff]
    have z : ∑ j ∈ Gᶜ ∩ H, Z j*(D j)^2 = 0 := by
      apply sum_eq_zero
      intro j hj
      unfold D P
      rw [(high j (mem_inter.mp hj).2).2.2.1,vp,vp,rev j,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    rw [z,add_zero]
    apply le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ds j) (pZ j))
    rw [←sum_mul]
    apply (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans
    field_simp
    <;> nlinarith [sq_nonneg e]
  intro Q ql qh
  rw [←sum_sdiff sub,diff]
  have a : (∑ j ∈ Gᶜ \ H, Z j*(Q.eval (Y j^2))^2) ≤ 10^44/K := by
    calc
      _ ≤ ∑ j ∈ Gᶜ \ H, Z j*(10^12)^2 := by
        apply sum_le_sum
        intro j hj
        have b := low j (mem_sdiff.mp hj).2
        have y := ql (Y j) (by rw [abs_of_nonneg b.2.1];exact b.2.2.1)
        apply mul_le_mul_of_nonneg_left _ (pZ j)
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) y 2
      _ ≤ _ := by
        rw [←sum_mul]
        apply (mul_le_mul_of_nonneg_right tail (sq_nonneg _)).trans
        field_simp
        <;> norm_num
  have r : (∑ j ∈ Gᶜ ∩ H, Z j*(Q.eval (Y j^2))^2) ≤ 10^16/K := by
    calc
      _ ≤ ∑ j ∈ Gᶜ ∩ H, (w j*(Q.eval (X j^2))^2)/K := by
        apply sum_le_sum
        intro j hj
        obtain ⟨_,_,hy,hz⟩ := high j (mem_inter.mp hj).2
        rw [hy,←div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ ≤ _ := by
        rw [←sum_div]
        apply div_le_div_of_nonneg_right _ kp.le
        apply le_trans _ qh
        exact sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) (V.pp j).le) (sq_nonneg _)
  apply (add_le_add a r).trans
  rw [←add_div]
  exact div_le_div_of_nonneg_right (by norm_num) kp.le
