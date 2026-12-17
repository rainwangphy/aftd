import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainTightShiftedWeights
import AFTD.Kb.Physics.SpringChainTightPhaseQuantization
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.SpringChainTightReflectedPhase
import AFTD.Kb.Physics.SpringChainTightCarrierRows
import AFTD.Kb.Physics.SpringChainTrialEnergyPackage
import AFTD.Kb.Physics.CradleSlowPhaseEnergy
import AFTD.Kb.Physics.CradleArcsineIntervalBounds
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.CradleTightWavePhase
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.CradleLocalPhaseTracking
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile
import AFTD.Kb.Tcs.F

/-!
# spring_chain_tight_resolvent_lower

Topic: classical_mechanics   Node: 15b804255a16

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

For n≥10⁵⁰ in the tight central quadratic chain put X=u/(n/100) and assume nXⱼ≤1000j. If n/200≤S≤2n, J≥1 and 10⁶⁰J≤n then every displacement row through n/2 has energy ≥10⁻⁶⁰ under weights (J/S)d₀²V.pⱼ/(Xⱼ²+(J/S)²).
-/

section
open Finset CradleSegment
set_option maxHeartbeats 2700000

theorem spring_chain_tight_low_weight {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (j : Fin (n+1)) (low : u j/((n:ℝ)/100) ≤ 1/10^25) :
    1/1000 ≤ (n:ℝ)*(d 0^2*V.p j) ∧ (n:ℝ)*(d 0^2*V.p j) ≤ 10^12 := by
  have pn' : 10^21 ≤ n := by omega
  have np : 10^50 ≤ (n:ℝ) := by exact_mod_cast pn
  have nr : 0 < (n:ℝ) := by linarith
  have pd := f.pos 0 (by omega)
  have hx := CradleLowPick.square u0 mono
  have hp := V.pp j
  have pu : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  let L := (n:ℝ)/100
  let y := u j/L
  have lp : 0<L := by unfold L;positivity
  have py : 0 ≤ y := div_nonneg pu lp.le
  have sy : y ≤ 1/10^25 := low
  constructor
  swap
  · rw [←mul_one ((10:ℝ)^12)]
    refine (spring_chain_tight_sample_bound pn pb sb c g f mono u0 V pu hp.le le_rfl ?_).1 ?_
    · intro p _
      rw [one_mul]
      exact single_le_sum (f:=fun k => V.p k*(p.eval (u k^2))^2)
        (fun k _ => mul_nonneg (V.pp _).le (sq_nonneg _)) (mem_univ j)
    change u j ≤ L/10^25
    linarith only [(div_le_iff₀ lp).mp low]
  obtain ⟨p,U,T,dp,vp,row⟩ := CradleTightBank.raw pn' pb sb c g f hx.injective u0 V
  have dz : d n=d 0 := by simpa using f.rev 0 (by omega)
  have each (i : Fin (n+1)) :
      V.v i j*d i.val^2*V.v i j ≤ 100*d 0^2 := by
    refine Fin.lastCases ?_ (fun l => ?_) i
    · have sq : V.v (Fin.last n) j ^2 = 1 := by rw [←sq_abs,V.last,one_pow]
      rw [Fin.val_last,dz]
      nlinarith only [congrArg (fun x => x*d 0^2) sq,sq_nonneg (d 0)]
    obtain ⟨_,_,e,_,approx,_⟩ := row l
    have h := approx y (by rw [abs_of_nonneg py];linarith)
    rw [abs_of_nonneg py] at h
    let θ := ∑ k ∈ range l.val, 2*Real.arcsin (L/(2*b (2*k+1))*y)
    have he : |(U l.val).eval y-Real.cos θ| ≤ 1/10^8 := by
      apply (le_add_of_nonneg_right (abs_nonneg _)).trans
      apply h.trans
      linarith only [sy,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10^50) np]
    have sm : |(U l.val).eval y| ≤ 2 := by
      linarith only [he,Real.abs_cos_le_one θ,abs_sub_abs_le_abs_sub ((U l.val).eval y) (Real.cos θ)]
    let w := Real.sqrt (b (2*l.val+1)/b 1)
    have eq : (U l.val).eval y=w*(1/d 0)*d l.val*V.v l.castSucc j := by
      have ep := (e y).1
      rw [show (n:ℝ)/100*y=u j by change L*(u j/L)=u j;field_simp,vp] at ep
      exact ep
    have ws : 1/2 ≤ w^2 := by
      have pa := c.p (2*l.val+1) (by omega) (by omega)
      have p1 := c.p 1 (by omega) (by omega)
      rw [show w^2 = b (2*l.val+1)/b 1 from Real.sq_sqrt (by positivity),le_div_iff₀ p1]
      linarith only [(CradleTight.bonds pn' pb sb c g (2*l.val+1) (by omega) (by omega)).1,
        (CradleTight.bonds pn' pb sb c g 1 (by omega) (by omega)).2.2 (Or.inl rfl)]
    have v : d 0^2*((U l.val).eval y)^2 = w^2*(d l.val^2*V.v l.castSucc j^2) := by
      rw [eq]
      field_simp
    have b1 := pow_le_pow_left₀ (abs_nonneg _) sm 2
    rw [sq_abs] at b1
    rw [Fin.val_castSucc]
    linarith only [v,mul_le_mul_of_nonneg_right ws (show 0 ≤ d l.val^2*V.v l.castSucc j^2 by positivity),
      mul_le_mul_of_nonneg_left b1 (sq_nonneg (d 0)),sq_nonneg (d 0)]
  have norm := V.complete j j
  rw [if_pos rfl] at norm
  have tot := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at tot
  have bound := mul_le_mul_of_nonneg_right tot hp.le
  rw [norm] at bound
  linarith only [bound,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by linarith)
    (show 0 ≤ d 0^2*V.p j by positivity)]
end

section
open Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

namespace CradleTightPrefix
lemma intervals {n : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1) :
    let P := fun (i : ℕ) (x : ℝ) => ∑ j ∈ Finset.range i, 2*Real.arcsin (a j*x)
    let D := fun i => ∑ j ∈ Finset.range i, 2*a j
    ∀ i ≤ n, 0 ≤ D i ∧ D i ≤ D n ∧
      ∀ t x y : ℝ, t ≤ 1/2 → 0 ≤ x → x ≤ t → 0 ≤ y → y ≤ t →
        |P i y-P i x-D i*(y-x)| ≤ D i*(2*t^2)*|y-x| ∧
        D i*|y-x| ≤ |P i y-P i x| := by
  intro P D i hi
  have ci := cradle_tight_arcsine_slopes a ha i hi
  have e : CradleSlope.slope a i 0 = D i := CradleSlope.zero a i
  have di : (i:ℝ)/200 ≤ D i := ci.1.trans e.le
  have pi : 0 ≤ D i := (by positivity : (0:ℝ) ≤ i/200).trans di
  refine ⟨pi,sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun j hj _ => by linarith [(ha j (mem_range.mp hj)).1]),?_⟩
  intro t x y st px sx py sy
  have df (z : ℝ) (hz : z ∈ Set.Icc 0 t) :
      HasDerivAt (P i) (CradleSlope.slope a i z) z :=
    (ci.2.2 z hz.1 (hz.2.trans st)).1
  obtain ⟨z,hz,_,eq⟩ := CradleTrack.mv py sy df x ⟨px,sx⟩
  let u := CradleSlope.slope a i z
  have lb : D i*(z^2/320000) ≤ u-D i := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.1
  have ub : u-D i ≤ D i*(2*z^2) := by rw [←e];exact (ci.2.2 z hz.1 (hz.2.trans st)).2.2.1
  have pos : 0 ≤ u-D i := (by positivity : 0 ≤ D i*(z^2/320000)).trans lb
  change P i y-P i x = u*(y-x) at eq
  rw [eq,←sub_mul,abs_mul,abs_of_nonneg pos,abs_mul,abs_of_nonneg (by linarith : 0 ≤ u)]
  have ts : z^2 ≤ t^2 := pow_le_pow_left₀ hz.1 hz.2 2
  exact ⟨mul_le_mul_of_nonneg_right (ub.trans (by gcongr)) (abs_nonneg _),
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)⟩

lemma portions {n N : ℕ} (a : ℕ → ℝ)
    (ha : ∀ j < n, 1/400 ≤ a j ∧ a j ≤ 1) (i : ℕ) (hi : 2*i ≤ n)
    (x : ℕ → ℝ) (zx : x 0=0) (hx : ∀ j ≤ N, 0 ≤ x j ∧ x j ≤ 1/100) :
    let P := fun (h : ℕ) (w : ℝ) => ∑ k ∈ Finset.range h, 2*Real.arcsin (a k*w)
    0 < (∑ k ∈ Finset.range n, 2*a k) →
    5*(∑ k ∈ Finset.range i, 2*a k) ≤ 4*(∑ k ∈ Finset.range n, 2*a k) →
    (∀ j ≤ N, |P n (x j)-Real.pi*j| ≤ 1/1000) →
    (N:ℝ)/30000 ≤ ∑ j ∈ Finset.range N, Real.cos (P i (x j))^2 := by
  intro P ps di q
  let D := fun h => ∑ k ∈ range h, 2*a k
  let S := D n
  change 0 < S at ps
  have all := intervals a ha
  obtain ⟨pi,_,bi⟩ := all i (by omega)
  have bn := (all n le_rfl).2.2
  let τ := D i/S
  have pt : 0 ≤ τ := div_nonneg pi ps.le
  have st : τ ≤ 4/5 := (div_le_iff₀ ps).mpr (by linarith only [di])
  have eq : τ*S=D i := div_mul_cancel₀ _ ps.ne'
  let θ := fun j : ℕ => P i (x j)-τ*(P n (x j)-Real.pi*j)
  have first : θ 0=0 := by simp [θ,P,zx]
  have step (j : ℕ) (hj : j < N) : |θ (j+1)-θ j-Real.pi*τ| ≤ τ/100 := by
    obtain ⟨p,r⟩ := hx j hj.le
    obtain ⟨p',r'⟩ := hx (j+1) hj
    obtain ⟨dn,an⟩ := bn _ _ _ (by norm_num) p r p' r'
    have du := (bi _ _ _ (by norm_num) p r p' r').1
    let δ := x (j+1)-x j
    let F := fun k => P k (x (j+1))-P k (x j)
    have h : S*|δ| ≤ 5 := by
      apply an.trans
      have g := abs_le.mp (q j hj.le)
      have g' := abs_le.mp (q (j+1) hj)
      push_cast at g'
      rw [abs_le]
      constructor <;> linarith only [g,g',Real.pi_lt_four,Real.pi_pos]
    have e : θ (j+1)-θ j-Real.pi*τ = (F i-D i*δ)-τ*(F n-S*δ) := by
      unfold θ F
      push_cast
      linear_combination -δ*eq
    rw [e]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg pt]
    apply (add_le_add du (mul_le_mul_of_nonneg_left dn pt)).trans
    change D i * (2*(1/100)^2)*|δ| + τ*(S*(2*(1/100)^2)*|δ|) ≤ _
    rw [←eq]
    linarith only [mul_le_mul_of_nonneg_left h pt,pt]
  have lo := cradle_slow_phase_energy pt st θ first step
  have comp (j) (hj : j ∈ range N) :
      Real.cos (θ j)^2 ≤ 2*Real.cos (P i (x j))^2+2*(1/1000)^2 := by
    have dif : |Real.cos (θ j)-Real.cos (P i (x j))| ≤ 1/1000 := by
      apply (Real.abs_cos_sub_cos_le _ _).trans
      unfold θ
      rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg pt]
      exact (mul_le_mul_of_nonneg_left (q j (mem_range.mp hj).le) pt).trans (by linarith)
    have sq := pow_le_pow_left₀ (abs_nonneg _) dif 2
    rw [sq_abs] at sq
    linarith only [sq,sq_nonneg (Real.cos (θ j)-2*Real.cos (P i (x j)))]
  have est := lo.trans (sum_le_sum comp)
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at est
  linarith [Nat.cast_nonneg (α:=ℝ) N]

end CradleTightPrefix
open CradleSegment
theorem spring_chain_tight_prefix_energy {n : ℕ} {B : ℝ} {b d : ℕ → ℝ} {u : Fin (n+1) → ℝ}
     (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n) {N : ℕ} (pN : 1 ≤ N) (sN : N ≤ n)
    (Z Y : Fin (n+1) → ℝ) (pZ : ∀ j, 0 ≤ Z j)
    (old : ∀ j, |Y j-V.v i j| ≤ 1/10^5)
    (hz : ∀ j : Fin (n+1), j.val ≤ N →
      u j/((n:ℝ)/100) ≤ 1/10^25 ∧ 1/(10^25*(N:ℝ)) ≤ Z j) :
    1/10^60 ≤ ∑ j, Z j*(Y j)^2 := by
  have pn' : 10^21 ≤ n := by omega
  have n1 : 1 ≤ n := by omega
  have np : 10^50 ≤ (n:ℝ) := by exact_mod_cast pn
  have bp : 0 < B := by linarith
  let L := (n:ℝ)/100
  have lp : 0 < L := by unfold L;positivity
  have nn (j) : 0 ≤ u j := by simpa [u0] using mono.monotone (Fin.zero_le j)
  have hinj : Function.Injective (fun j => u j^2) :=
    (show StrictMono (fun j => u j^2) from fun i j h => (sq_lt_sq₀ (nn i) (nn j)).mpr (mono h)).injective
  obtain ⟨_,p,_,_,_,vp,row⟩ := spring_chain_tight_carrier_rows pn' pb sb c g f hinj u0 V
  let F := fun j : ℕ => if h : j ≤ n then (⟨j,by omega⟩ : Fin (n+1)) else 0
  have fe (j : ℕ) (hj : j ≤ N) : (F j).val=j := by
    unfold F
    rw [dif_pos (hj.trans sN)]
  let a := fun j => L/(2*b (2*j+1))
  let x := fun j => u (F j)/L
  let P := fun h y => ∑ j ∈ range h, 2*Real.arcsin (a j*y)
  have ran (j) (hj : j ≤ N) : 0 ≤ x j ∧ x j ≤ 1/10^25 :=
    ⟨div_nonneg (nn _) lp.le,(hz (F j) (by rw [fe j hj];exact hj)).1⟩
  have z : x 0=0 := by
    unfold x
    rw [show F 0=0 by exact Fin.ext (fe _ (Nat.zero_le N)),u0,zero_div]
  have en : 1/(n:ℝ) ≤ 1/10^25 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have phase (j) (hj : j ≤ N) : |P n (x j)-Real.pi*j| ≤ 1/1000 := by
    have l := (ran j hj).2
    have low : u (F j) ≤ (n:ℝ)/10^21 := by
      rw [le_div_iff₀ (by positivity)]
      unfold x at l
      rw [div_le_div_iff₀ lp (by positivity)] at l
      unfold L at l
      linarith [nn (F j)]
    have h := spring_chain_tight_phase_quantization pn' pb sb c g f mono u0 V (F j) low
    have eq : P n (x j) = ∑ k ∈ range n, 2*Real.arcsin (u (F j)/(2*b (2*k+1))) := by
      refine sum_congr rfl fun k _ => ?_
      have d : a k*x j = u (F j)/(2*b (2*k+1)) := by unfold a x;field_simp
      rw [d]
    rw [eq]
    rw [fe j hj] at h
    apply h.trans
    have sn : u (F j)/(n:ℝ) ≤ x j := by
      unfold x
      exact div_le_div_of_nonneg_left (nn _) lp (by unfold L;linarith)
    linarith only [sn,en,l]
  obtain ⟨ha,rf⟩ := spring_chain_tight_reflected_phase pn' pb sb c g
  let D := fun i => ∑ j ∈ range i, 2*a j
  have di : 5*D i.val ≤ 4*D n := by
    have t := (rf i.val (by omega) 0 le_rfl (by norm_num)).1
    simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,Real.sqrt_one,div_one,mul_one] at t
    change |D n-D i.val-D (n-i.val)| ≤ 640000 at t
    have m : D i.val ≤ D (n-i.val) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j hj _ => by
        have l : 1/400 ≤ a j := (ha j (by have := mem_range.mp hj;omega)).1
        linarith)
    have r := (cradle_tight_arcsine_slopes (n:=n) a ha n le_rfl).1
    change (n:ℝ)/200 ≤ CradleSlope.slope a n 0 at r
    rw [CradleSlope.zero] at r
    change (n:ℝ)/200 ≤ D n at r
    linarith only [m,(abs_le.mp t).1,r,np]
  have ps : 0 < ∑ j ∈ range n, 2*a j := by
    exact sum_pos (fun j hj => by linarith [(ha j (mem_range.mp hj)).1]) ⟨0,mem_range.mpr n1⟩
  have base := CradleTightPrefix.portions a ha i.val si x z
    (N:=N) (fun j hj => ⟨(ran j hj).1,(ran j hj).2.trans (by norm_num)⟩) ps di phase
  let A := 10^25*(N:ℝ)
  have ap : 0 < A := by unfold A;positivity
  have each (j : ℕ) (hj : j ∈ range N) :
      Real.cos (P i.val (x j))^2 ≤ 2*A*(Z (F j)*Y (F j)^2)+2*(1/1000)^2 := by
    have h := (mem_range.mp hj).le
    have l := (ran j h).2
    have sy : |x j| ≤ 1/10^19 := by rw [abs_of_nonneg (ran j h).1];linarith
    let k : Fin n := ⟨i.val,by omega⟩
    have hw := ((row k).2.2.2.1 (x j) sy).2.1
    change |(p i).eval ((u (F j)/((n:ℝ)/100))^2)-Real.cos (P i.val (x j))| ≤
      4*(10^16*(1/(n:ℝ)+|x j|)) at hw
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
end

open Finset CradleSegment
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
namespace CradleTightScale
lemma lower {n S J Y w : ℝ} (pn : 0 < n) (ps : n/200 ≤ S) (pj : 0 < J)
    (sy : 0 ≤ Y) (bound : S*Y ≤ 10^6*J) (pw : 1/1000 ≤ n*w) :
    1/(10^21*J) ≤ (J/S)*w/(Y^2+(J/S)^2) := by
  have sp : 0 < S := by linarith
  have wp : 0 < w := pos_of_mul_pos_right (by linarith : 0 < n*w) pn.le
  have h : 1/200000 ≤ S*w := by
    linarith only [pw,mul_le_mul_of_nonneg_right ps wp.le]
  have sq := pow_le_pow_left₀ (mul_nonneg sp.le sy) bound 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  linarith only [sq,mul_le_mul_of_nonneg_right h (sq_nonneg J),sq_nonneg J]
end CradleTightScale

theorem spring_chain_tight_resolvent_lower {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : Chain (2*n) b) (g : Flat n B b) (f : Profile n b d)
    {u : Fin (n+1) → ℝ} (mono : StrictMono u) (u0 : u 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (i : Fin (n+1)) (si : 2*i.val ≤ n)
    {S J : ℝ} (ps : (n:ℝ)/200 ≤ S) (hs : S ≤ 2*n) (pj : 1 ≤ J) (sm : 10^60*J ≤ n) :
    let X := fun j => u j/((n:ℝ)/100)
    (∀ j, (n:ℝ)*X j ≤ 1000*j.val) →
    1/10^60 ≤ ∑ j, (J/S)*(d 0^2*V.p j)/(X j^2+(J/S)^2)*V.v i j^2 := by
  intro X loc
  have pn' : 0 < n := by omega
  have np : 0 < (n:ℝ) := by exact_mod_cast pn'
  have sp : 0 < S := by linarith
  have jp : 0 < J := by linarith
  have xp (j) : 0 ≤ X j := div_nonneg (by simpa [u0] using mono.monotone (Fin.zero_le j)) (by positivity)
  obtain ⟨N,pN,sN,nJ,Jn⟩ := CradlePack.floor (n:=n) pj (by linarith)
  let Z := fun j => (J/S)*(d 0^2*V.p j)/(X j^2+(J/S)^2)
  have pz (j) : 0 ≤ Z j := by have := V.pp j;unfold Z;positivity
  apply spring_chain_tight_prefix_energy pn pb sb c g f mono u0 V i si pN sN Z (V.v i) pz
    (by intro j;simp)
  intro j hj
  have le : (j.val:ℝ) ≤ J := le_trans (by exact_mod_cast hj : (j.val:ℝ) ≤ N) nJ
  have q : X j ≤ 1/10^25 := by
    apply le_of_mul_le_mul_left _ np
    linarith only [loc j,le,sm,pj]
  have h : S*X j ≤ 10^6*J := by
    linarith only [mul_le_mul_of_nonneg_right hs (xp j),loc j,le,pj]
  have wt := (spring_chain_tight_low_weight pn pb sb c g f mono u0 V j q).1
  refine ⟨q,le_trans ?_ (CradleTightScale.lower np ps jp (xp j) h wt)⟩
  apply one_div_le_one_div_of_le (by positivity)
  linarith
