import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.CradleTrialShiftedWeightBounds
import AFTD.Kb.Physics.CradleTrialCoreTail
import AFTD.Kb.Physics.SpringChainShiftedTrialEnergy
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# spring_chain_trial_energy_package

Topic: classical_mechanics   Node: 4d37e50c712f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Take N=floor J, H the unchanged nodes at X≥1/2 and G the core [10^8 J/M,MJ/10^8]. Use the original and shifted weight bounds and the rational tail sum to supply the hypotheses of the shifted trial energy theorem.

Let n≥10¹⁴, B≥16, X=u/(nB) normalized quadratic frequencies starting at zero with j/10≤nXⱼ≤200000j, X≤8. Assume shifts to nonnegative Y preserve zero, have size ≤100e/n, 0≤e≤10⁻⁴⁰, and either X≥1/2 is unchanged or both nodes are ≤1. Weights z are within factor 16 of w=d₀²V.p. For n/2≤S≤2n, 1≤M≤J and 10³⁰MJ≤n, take Z=(J/S)z/(Y²+(J/S)²) and K=2M+1. In the core [10⁸J/M,MJ/10⁸], Zⱼ≤10⁸J/(J²+floor(j/2)²). For row polynomials p interpolating the modes on X² with their degree bounds and 1≤i≤n/2 the Z-weighted square norm of pᵢ on Y² is ≥10⁻⁶⁰. Off the core the signed reflected residual against pₙ₋ᵢ costs ≤10⁶⁰e²/K in squared norm. The cost is ≤10⁶⁰/K for any polynomial bounded by 10¹² on [0,1] with old w-weighted squared norm ≤10¹⁶ on every subset where 1/2≤|X|≤8.
-/

open Finset
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace CradlePack

lemma index {n S j x y : ℝ} (pn : 1 ≤ n) (ps : n/2 ≤ S) (hs : S ≤ 2*n)
    (pj : j=0 ∨ 1 ≤ j) (z : j=0 → y=0)
    (lo : j/10 ≤ n*x) (hi : n*x ≤ 200000*j) (small : |n*(y-x)| ≤ 1/100) :
    j/40 ≤ S*y ∧ S*y ≤ 10^6*j := by
  rcases pj with h|h
  · rw [z h,h];norm_num
  obtain ⟨a,b⟩ := abs_le.mp small
  have py : 0 ≤ y := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ n*y) (by linarith)
  constructor <;> linarith only [mul_le_mul_of_nonneg_right ps py,mul_le_mul_of_nonneg_right hs py,
    lo,hi,a,b,h]

lemma floor {n : ℕ} {J : ℝ} (pj : 1 ≤ J) (small : 10^30*J ≤ n) :
    ∃ N : ℕ, 1 ≤ N ∧ N ≤ n ∧ (N:ℝ) ≤ J ∧ J ≤ 2*N := by
  let N := ⌊J⌋₊
  have le : (N:ℝ) ≤ J := Nat.floor_le (by linarith)
  have lb : J < (N:ℝ)+1 := Nat.lt_floor_add_one J
  have pn : 1 ≤ N := Nat.le_floor (by simpa using pj)
  have p : (1:ℝ) ≤ N := by exact_mod_cast pn
  have nn : (N:ℝ) ≤ n := by linarith
  exact ⟨N,pn,by exact_mod_cast nn,le,by linarith⟩

end CradlePack

theorem spring_chain_trial_energy_package {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^14 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (pi : 1 ≤ i.val) (si : 2*i.val ≤ n)
    (p : Fin (n+1) → Polynomial ℝ) (dp : ∀ h, (p h).natDegree ≤ h.val)
    (Y z : Fin (n+1) → ℝ) (y0 : Y 0=0)
    {S J M e : ℝ} (ps : (n:ℝ)/2 ≤ S) (hs : S ≤ 2*n)
    (pm : 1 ≤ M) (pj : M ≤ J) (sm : 10^30*M*J ≤ n)
    (pe : 0 ≤ e) (se : e ≤ 1/10^40) :
    let X := fun j => u j/((n:ℝ)*B)
    let w := fun j => d 0^2*V.p j
    let K := 2*M+1
    let Z := fun j => (J/S)*z j/(Y j^2+(J/S)^2)
    let G := (Finset.univ : Finset (Fin (n+1))).filter
      (fun j => 10^8*J/M ≤ j.val ∧ (j.val:ℝ) ≤ M*J/10^8)
    (∀ h j, (p h).eval (X j^2)=V.v h j) →
    (∀ j, w j/16 ≤ z j ∧ z j ≤ 16*w j) →
    (∀ j, (j.val:ℝ)/10 ≤ n*X j ∧ n*X j ≤ 200000*j.val) →
    (∀ j, X j ≤ 8 ∧ |Y j-X j| ≤ 100*e/n ∧ 0 ≤ Y j ∧
      ((1/2 ≤ X j ∧ Y j=X j) ∨ (X j ≤ 1 ∧ Y j ≤ 1))) →
    (∀ j ∈ G, Z j ≤ 10^8*J/(J^2+((j.val/2:ℕ):ℝ)^2)) ∧
    1/10^60 ≤ (∑ j, Z j*((p i).eval (Y j^2))^2) ∧
    (∑ j ∈ Gᶜ, Z j*((p i).eval (Y j^2)-(-1:ℝ)^j.val*(p i.rev).eval (Y j^2))^2) ≤
      10^60*e^2/K ∧
    ∀ Q : Polynomial ℝ, (∀ y : ℝ, |y| ≤ 1 → |Q.eval (y^2)| ≤ 10^12) →
      (∀ H : Finset (Fin (n+1)), (∀ j ∈ H, 1/2 ≤ |X j| ∧ |X j| ≤ 8) →
        (∑ j ∈ H, w j*((Q.eval (X j^2))^2)) ≤ 10^16) →
        (∑ j ∈ Gᶜ, Z j*(Q.eval (Y j^2))^2) ≤ 10^60/K := by
  intro X w K Z G vp cmp loc band
  have pn' : 1 ≤ n := by omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast pn'
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < (n:ℝ)*B := by positivity
  have sp : 0 < S := by linarith
  have j1 : 1 ≤ J := pm.trans pj
  have mJ := le_mul_of_one_le_left (show 0 ≤ J by linarith) pm
  have sm' : 10^30*J ≤ n := by linarith only [mJ,sm]
  have kp : 1 ≤ K := by unfold K;linarith
  have sk : 64*K*(J/S) ≤ 1 := by
    rw [←mul_div_assoc,div_le_iff₀ sp]
    unfold K
    linarith only [mJ,sm,ps,j1]
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  have sh (j) : |(n:ℝ)*(Y j-X j)| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos np,mul_comm]
    linarith only [(le_div_iff₀ np).mp (band j).2.1,se]
  have bounds (j : Fin (n+1)) : (j.val:ℝ)/40 ≤ S*Y j ∧ S*Y j ≤ 10^6*j.val := by
    apply CradlePack.index nr ps hs _ _ (loc j).1 (loc j).2 (sh j)
    · by_cases h : j=0
      · left; simp [h]
      right;exact_mod_cast (show 1 ≤ j.val from Fin.pos_of_ne_zero h)
    intro h
    have h' : j.val=0 := by exact_mod_cast h
    rw [show j=0 from Fin.ext h',y0]
  let H := (univ : Finset (Fin (n+1))).filter (fun j => 1/2 ≤ X j ∧ Y j=X j)
  have low (j) (hj : j ∉ H) : X j ≤ 1 ∧ Y j ≤ 1 :=
    (band j).2.2.2.resolve_left (fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  have wt (j) (hj : j ∉ H) : 1/1000 ≤ n*w j ∧ n*w j ≤ 64 :=
    spring_chain_quadratic_low_weight_bounds pn' pb c g f mono u0 V j
      ((div_le_one lp).mp (low j hj).1)
  obtain ⟨N,pN,sN,nJ,Jn⟩ := CradlePack.floor j1 sm'
  have init (j : Fin (n+1)) (hj : j.val ≤ N) :
      X j ≤ 1/10^14 ∧ j ∉ H ∧ S*Y j ≤ 10^6*J := by
    have le : (j.val:ℝ) ≤ J := le_trans (by exact_mod_cast hj : (j.val:ℝ) ≤ N) nJ
    have q : X j ≤ 1/10^14 := by
      apply le_of_mul_le_mul_left _ np
      linarith only [(loc j).2,le,sm',j1]
    refine ⟨q,fun h => ?_,?_⟩
    · linarith only [q,(mem_filter.mp h).2.1]
    linarith only [(bounds j).2,le]
  have hi (j) (hj : j ∈ H) : 1/2 ≤ Y j := by
    rw [(mem_filter.mp hj).2.2];exact (mem_filter.mp hj).2.1
  obtain ⟨pz,pre,high,up⟩ := cradle_trial_shifted_weight_bounds pn' ps hs j1 kp sk pN Jn Y w z H
    pw cmp (fun j hj => (init j hj).2) hi (fun j hj => ⟨(bounds j).1,wt j hj⟩)
  have tail := cradle_trial_core_tail pm pj Z H pz up
  have all := spring_chain_shifted_trial_energy pn pb c g f mono u0 V i pi si p dp Y Z y0 pz G H
    kp pe se pN sN vp (fun j hj => ⟨(init j hj).1,pre j hj⟩)
    (fun j hj => ⟨(mem_filter.mp hj).2.1,(band j).1,(mem_filter.mp hj).2.2,high j hj⟩)
    (fun j hj => ⟨(low j hj).1,(band j).2.2.1,(low j hj).2,(band j).2.1,
      le_trans (by norm_num) (wt j hj).1⟩) tail
  refine ⟨?_,all.1,all.2.1,?_⟩
  · intro j hj
    have ji := (mem_filter.mp hj).2.2
    have jh : j ∉ H := by
      intro bad
      have a := (mem_filter.mp bad).2.1
      linarith only [mul_le_mul_of_nonneg_left a np.le,(loc j).2,sm,ji,np]
    apply (up j jh).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact add_le_add le_rfl (pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast (Nat.div_le_self j.val 2)) _)
  intro Q a r
  apply all.2.2 Q a
  apply r
  intro j hj
  have v := (mem_filter.mp hj).2.1
  rw [abs_of_nonneg (by linarith : 0 ≤ X j)]
  exact ⟨v,(band j).1⟩
