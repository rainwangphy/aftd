import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.SpringChainReflectedOriginBound
import AFTD.Kb.Physics.SpringChainRepairedTrialDoubling
import AFTD.Kb.Physics.SpringChainRoundedTrialCarriers
import AFTD.Kb.Physics.SpringChainTrialEnergyPackage
import AFTD.Kb.Physics.CradleTrialParityWindow
import AFTD.Kb.Physics.CradleTrialScaleBudget
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticPhaseQuantization
import AFTD.Kb.Physics.SpringChainQuadraticReflectedPhase
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.Physics.CradleTrialWeightTails
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainQuadraticLowWeightBounds
import AFTD.Kb.Physics.CradleDyadicPolynomialStability
import AFTD.Kb.Physics.SpringChainReflectedTrialDoubling
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# spring_chain_deep_band_log_bound

Topic: classical_mechanics   Node: c8a00d4a457b

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use reflection at the zero atom on the first scale. For each subsequent doubling use the carrier polynomials on all meeting parity windows and the weighted tail estimates, falling back to the unmodified pair at level zero. Sum the log changes against the resonance budget. The log bound has no dependence on the length.

Take a quadratic chain n≥10¹⁴, B≥16, old normalized frequencies X=u/(nB) and a second spectral system W at frequencies Y, both strictly increasing from zero. At site i with 1≤i≤n/2 let A=q+√2 for integer q≥10⁸⁰, e=1/A, S=∑ nB/b₂ⱼ₊₁. The new weights after one positive rescaling are within factor 16 of d₀²V.p. Suppose j/10≤nXⱼ≤200000j, X≤8 and |Y−X|≤100e/n, Y≥0, with each pair either unchanged above or at 1/2 or both ≤1. On every nonzero parity window of length H with X≤t, 0≤t≤10⁻¹¹, At≤10⁻¹⁵ and A(10⁹(1/n+t)+8t²H)≤1/√H, require the saw count and repair bounds (1000√H interval count error and 4004√H edits, original samples in [−1/2,1/2), repaired v in [−3/2,3/2]) and ASX=π(j+2l+2v) for integral l, S(Y−X)=−2πev. For every natural L with (10³⁰A)²2^L≤n² there is a row polynomial p of degree ≤i interpolating the old displacements on X² such that for any row polynomial r of degree ≤i interpolating the new displacements on Y² one has |log(p(−U)/r(−U))|≤10⁷⁵e at U=2^(L+1)/S².
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 3500

namespace CradleDeep
open CradleScale
variable {n : ℕ} {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ} {i : Fin (n+1)}
  {p q : Polynomial ℝ} {a U z e : ℝ}

lemma nz (V : CradleCuts.Spectral x m k) (px : ∀ j, 0 ≤ x j)
    (dp : p.natDegree ≤ i.val) (vp : ∀ j, p.eval (x j)=V.v i j)
    (pa : 0 < a) : p.eval (-a) ≠ 0 := by
  have op : ort x V.p p i.val := by
    intro f df
    simp only [proj,vp]
    exact zero_poly V i f df
  have pp : 0 < E V.p (ev x p) := by
    have w := V.orth i i
    rw [if_pos rfl] at w
    simp only [E,ev,vp,pow_two,←mul_assoc,w]
    exact one_div_pos.mpr (V.hm _)
  exact nonroot dp op px (fun j => (V.pp j).le) pp pa

lemma coarse (W : CradleCuts.Spectral x m k) (hx : StrictMono x) (x0 : x 0=0)
    (dp : p.natDegree ≤ i.val) (dq : q.natDegree ≤ i.val) (vq : ∀ j, q.eval (x j)=W.v i j)
    (pu : 0 < U) (pz : 0 < z) (pe : 0 ≤ e) (se : e ≤ 1/10^80)
    (na : p.eval (-U) ≠ 0) (nb : p.eval (-(2*U)) ≠ 0)
    (s : Polynomial ℝ) (ds : s.natDegree ≤ i.rev.val)
    (norm : 1/10^60 ≤ (∑ j, z*W.p j/(x j+U)*p.eval (x j)^2))
    (tail : (∑ j, z*W.p j/(x j+U)*(p.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))^2)
      ≤ 10^60*e^2) :
    |Real.log (p.eval (-(2*U))/q.eval (-(2*U))) - Real.log (p.eval (-U)/q.eval (-U))| ≤
      10^68*e := by
  have deg : s.natDegree + i.val ≤ n := by rw [Fin.val_rev] at ds;omega
  let δ := 10^60*e
  have pd : 0 ≤ δ := by unfold δ;positivity
  have sd : δ ≤ 1/100 := by unfold δ; linarith only [se]
  have rel : (∑ j, W.p j/(x j+U)*(p.eval (x j)-(-1:ℝ)^j.val*s.eval (x j))^2) ≤
      δ^2*(∑ j, W.p j/(x j+U)*p.eval (x j)^2) := by
    apply le_of_mul_le_mul_left _ pz
    rw [mul_left_comm z (δ^2),mul_sum,mul_sum]
    simp only [←mul_assoc z,←mul_div_assoc z]
    exact tail.trans ((le_of_eq (by unfold δ;ring : 10^60*e^2=δ^2*(1/10^60))).trans
      (mul_le_mul_of_nonneg_left norm (sq_nonneg _)))
  have h := spring_chain_reflected_trial_doubling W hx x0 i dq vq pu pd sd dp deg na nb rfl
    (by rw [div_self nb,sub_self,abs_zero];exact pd) rel
  apply h.trans
  unfold δ
  linarith only [pe]

lemma major {J : ℝ} (pj : 1 ≤ J) (n : ℕ) :
    let w := fun j : ℕ => 10^8*J/(J^2+(j:ℝ)^2)
    (∀ j, 0 ≤ w j) ∧ Antitone w ∧
      (∑ j ∈ range (n+1), w j) ≤ 10^60/10^23 := by
  intro w
  refine ⟨fun j => by unfold w;positivity,?_,?_⟩
  · intro i j ij
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ij) 2))
  have h := (cradle_trial_weight_tails (by norm_num : (1:ℝ) ≤ 1) pj (n+1)).1
  unfold w
  simp only [mul_div_assoc,←mul_sum]
  dsimp only at h
  linarith only [h]

lemma level {M J A n : ℝ} (pM : 1 ≤ M) (pj : 1 ≤ J) (pa : 1 ≤ A)
    (h : 10^30*A*M^128*J ≤ n) :
    10^30*M*J ≤ n ∧ M*J ≤ n := by
  have pm := le_self_pow₀ pM (by norm_num : (128:ℕ) ≠ 0)
  have u : M*J ≤ A*M^128*J := by
    have p : 0 ≤ M := by linarith
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact pm.trans (le_mul_of_one_le_left (by positivity) pa)
  have z : 0 ≤ M*J := by positivity
  constructor <;> linarith only [u,h,z]

end CradleDeep

theorem spring_chain_deep_band_log_bound {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^14 ≤ n) (pb : 16 ≤ B) (c : CradleSegment.Chain (2*n) b)
    (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u Y m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (mono : StrictMono u) (u0 : u 0=0) (my : StrictMono Y) (y0 : Y 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) m k)
    (i : Fin (n+1)) (pi : 1 ≤ i.val) (si : 2*i.val ≤ n)
    (q : ℤ) (pq : 10^80 ≤ q) (L : ℕ)
    (z : ℝ) (pz : 0 < z)
    (cmp : ∀ j, d 0^2*V.p j/16 ≤ z*W.p j ∧ z*W.p j ≤ 16*(d 0^2*V.p j)) :
    let X := fun j => u j/((n:ℝ)*B)
    let S := ∑ j ∈ Finset.range n, 2*((n:ℝ)*B/(2*b (2*j+1)))
    let A := (q:ℝ)+Real.sqrt 2
    let e := 1/A
    (10^30*A)^2*2^L ≤ (n:ℝ)^2 →
    (∀ j, (j.val:ℝ)/10 ≤ n*X j ∧ n*X j ≤ 200000*j.val) →
    (∀ j, X j ≤ 8 ∧ |Y j-X j| ≤ 100*e/n ∧ 0 ≤ Y j ∧
      ((1/2 ≤ X j ∧ Y j=X j) ∨ (X j ≤ 1 ∧ Y j ≤ 1))) →
    (∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^11 → A*t ≤ 1/10^15 →
      A*(10^9*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 4004*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 1000*Real.sqrt L) ∧
        ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
          S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l)) →
    ∃ p : Polynomial ℝ, p.natDegree ≤ i.val ∧ (∀ j, p.eval (X j^2)=V.v i j) ∧
      ∀ r : Polynomial ℝ, r.natDegree ≤ i.val → (∀ j, r.eval (Y j^2)=W.v i j) →
        let U := fun l : ℕ => (2:ℝ)^l/S^2
        |Real.log (p.eval (-(U (L+1)))/r.eval (-(U (L+1))))| ≤ 10^75*e := by
  intro X S A e cap loc band repairs
  have pn' : 1 ≤ n := by omega
  have pn'' : 10^11 ≤ n := by omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast pn'
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < (n:ℝ)*B := by positivity
  have qp : (10:ℤ) ≤ q := by omega
  have qr : (10:ℝ)^80 ≤ q := by exact_mod_cast pq
  have pa : 10^80 ≤ A := by unfold A;linarith [Real.sqrt_nonneg 2]
  have pa' : 1 ≤ A := by linarith
  have ap : 0 < A := by linarith
  have pe : 0 < e := by unfold e; positivity
  have se : e ≤ 1/10^80 := one_div_le_one_div_of_le (by norm_num) pa
  let a := fun j => (n:ℝ)*B/(2*b (2*j+1))
  let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ range h, 2*Real.arcsin (a j*x)
  let D := fun h => ∑ j ∈ range h, 2*a j
  let τ := D i.val/S
  have ha := (spring_chain_quadratic_reflected_phase pn' pb c g).1
  have l := cradle_arcsine_slope_control a ha n le_rfl
  have ps := l.1
  have hs := l.2.1
  change (n:ℝ)/2 ≤ CradleSlope.slope a n 0 at ps
  change CradleSlope.slope a n 0 ≤ 2*n at hs
  rw [CradleSlope.zero] at ps hs
  change (n:ℝ)/2 ≤ S at ps
  change S ≤ 2*n at hs
  have sp : 0 < S := by linarith
  have top : ((q:ℝ)+4)*2^L ≤ S^2 := by
    have h : 4*((q:ℝ)+4) ≤ (10^30*A)^2 := by
      have g1 : (q:ℝ) ≤ A := by unfold A;linarith [Real.sqrt_nonneg 2]
      nlinarith only [g1,pa',sq_nonneg (A-1)]
    linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℝ)^L),cap,
      pow_le_pow_left₀ (by positivity) ps 2]
  have um := CradleLowPick.square u0 mono
  have ym := CradleLowPick.square y0 my
  have yz : Y 0^2=0 := by simp [y0]
  have sh (j) : |(n:ℝ)*(Y j-X j)| ≤ 1/100 := by
    rw [abs_mul,abs_of_pos np,mul_comm]
    linarith only [(le_div_iff₀ np).mp (band j).2.1,se]
  have quant (j) (h : X j ≤ 1/10^11) :
      |P n (X j)-Real.pi*j.val| ≤ 10^8*(1/(n:ℝ)+X j) := by
    have low : u j ≤ (n:ℝ)*B/10^11 := by
      linarith only [(div_le_iff₀ lp).mp h]
    have val := spring_chain_quadratic_phase_quantization pn'' pb c g f mono u0 V j low
    have eq : P n (X j)=∑ l ∈ range n, 2*Real.arcsin (u j/(2*b (2*l+1))) := by
      apply sum_congr rfl
      intro l hl
      have b0 := c.p (2*l+1) (by omega) (by have := mem_range.mp hl;omega)
      have eq' : a l*X j=u j/(2*b (2*l+1)) := by unfold a X;field_simp
      rw [eq']
    rw [eq];exact val
  obtain ⟨p,κ,dp,vp,at',total,act⟩ := spring_chain_rounded_trial_carriers pn'' pb c g f
    um.injective u0 V i.val pi si q qp L top
  refine ⟨p i,dp i,vp i,?_⟩
  intro r dr vr U
  have nonzero (t : ℝ) (pt : 0 < t) : (p i).eval (-t) ≠ 0 := by
    obtain ⟨V',_,ev⟩ := spring_chain_dilated_spectral_data V (1/((n:ℝ)*B)) (by positivity)
    apply CradleDeep.nz V' (fun _ => sq_nonneg _) (dp i) _ pt
    intro j
    rw [ev,←vp i j,show 1/((n:ℝ)*B)*u j=X j by unfold X;ring]
  let R (u : ℝ) := Real.log ((p i).eval (-u)/r.eval (-u))
  have origin : |R (U 0)| ≤ 2*(10^33*e) := by
    have cap' : (10^30*A)^2 ≤ (n:ℝ)^2 :=
      le_trans (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by norm_num))) cap
    have bound : 10^30*A ≤ (n:ℝ) := le_of_sq_le_sq cap' np.le
    have sm : (10:ℝ)^30*1*1 ≤ n := by linarith only [bound,pa']
    have empty : (univ : Finset (Fin (n+1))).filter
        (fun j => (10:ℝ)^8*1/1 ≤ j.val ∧ (j.val:ℝ) ≤ 1*1/10^8)=∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp hj).2
      linarith only [h₁,h₂]
    have tail := (spring_chain_trial_energy_package pn pb c g f mono u0 V i pi si p dp Y
      (fun j => z*W.p j) y0 ps hs le_rfl le_rfl sm pe.le (by linarith only [se]) vp cmp loc band).2.2.1
    rw [empty,compl_empty] at tail
    have p0 : (p i).eval 0=1 := by simpa [u0,V.dc] using vp i 0
    have wt := (spring_chain_quadratic_low_weight_bounds pn' pb c g f mono u0 V 0
      (by rw [u0];exact lp.le)).1
    have wz : 1/32000 ≤ S*(z*W.p 0) := by
      linarith only [wt,mul_le_mul_of_nonneg_left (cmp 0).1 np.le,
        mul_le_mul_of_nonneg_right ps (mul_pos pz (W.pp 0)).le]
    have pu : 0 < U 0 := by unfold U;positivity
    have qe : (1/S*z)*(W.p 0/U 0)=S*(z*W.p 0) := by unfold U;rw [pow_zero];field_simp
    have ref : |(p i).eval (-(U 0))/r.eval (-(U 0))-1| ≤ 10^33*e := by
      apply spring_chain_reflected_origin_bound W ym yz i dr vr pu (by positivity) (dp i) p0
        (s:=p i.rev) (by have := dp i.rev;rw [Fin.val_rev] at this;omega)
      apply le_of_mul_le_mul_left _ (show 0 < 1/S*z by positivity)
      rw [←mul_assoc (1/S*z) (W.p 0/U 0),qe,mul_sum]
      have eq0 : U 0=(1/S)^2 := by simp [U]
      simp only [eq0,←mul_assoc (1/S*z),←mul_div_assoc (1/S*z)]
      simp only [←mul_assoc (1/S) z] at tail
      apply tail.trans
      linarith only [mul_le_mul_of_nonneg_right wz (sq_nonneg e),sq_nonneg e]
    exact CradleMirror.log (by positivity) (by linarith only [se]) ref
  have each (l : ℕ) (hl : l ≤ L) :
      |R (U (l+1))-R (U l)| ≤ 10^68*e*(1/2^(κ l)) := by
    obtain ⟨lo,hi,hc⟩ := act l hl
    let J := Real.sqrt ((2:ℝ)^l)
    let M := (2:ℕ)^(4*κ l)
    let K := 2*(M:ℝ)+1
    let G := (univ : Finset (Fin (n+1))).filter
      (fun j => 10^8*J/M ≤ j.val ∧ (j.val:ℝ) ≤ M*J/10^8)
    have mp : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by unfold M;positivity)
    have mr : (1:ℝ) ≤ M := by exact_mod_cast mp
    have me : (M:ℝ)=2^(4*κ l) := by unfold M;push_cast;rfl
    have jp : 0 < J := by unfold J;positivity
    have sj : J^2=2^l := Real.sq_sqrt (by positivity)
    have j1 : 1 ≤ J := by
      have b : (1:ℝ) ≤ 2^l := one_le_pow₀ (by norm_num)
      nlinarith only [jp,sj,b]
    have lev := cradle_trial_scale_budget nr pa' ps hs lo hi hl cap jp sj
    dsimp only at lev
    rw [←me] at lev
    obtain ⟨big,small,st,sm,fit⟩ := lev
    have mj := (le_self_pow₀ mr (by norm_num : (128:ℕ) ≠ 0)).trans big
    obtain ⟨s1,s2⟩ := CradleDeep.level mr j1 pa' small
    have uu : U l=(J/S)^2 := by unfold U;rw [div_pow,sj]
    have ud : U (l+1)=2*U l := by unfold U;rw [pow_succ];ring
    have pu : 0 < U l := by rw [uu];positivity
    have nz := nonzero _ pu
    have nz2 := nonzero (2*U l) (by positivity)
    let z' := J/S*z
    have pz' : 0 < z' := by unfold z';positivity
    let Z := fun j => z'*W.p j/(Y j^2+U l)
    have energy := spring_chain_trial_energy_package pn pb c g f mono u0 V i pi si p dp Y
      (fun j => z*W.p j) y0 ps hs mr mj s1 pe.le (by linarith only [se]) vp cmp loc band
    dsimp only at energy
    simp_rw [←mul_assoc (J/S) z,←uu] at energy
    obtain ⟨core,norm,tail,off⟩ := energy
    rw [ud]
    by_cases zero : κ l=0
    · have m1 : (M:ℝ)=1 := by rw [me,zero];norm_num
      have empty : G=∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨u',v'⟩ := (mem_filter.mp hj).2
        rw [m1,div_one] at u'
        rw [m1,one_mul] at v'
        linarith only [u',v',jp]
      have tt : (∑ j ∈ Gᶜ, Z j*((p i).eval (Y j^2)-
          (-1:ℝ)^j.val*(p i.rev).eval (Y j^2))^2) ≤ 10^60*e^2/K := tail
      rw [empty,compl_empty] at tt
      have t1 : 1 ≤ K := by unfold K;linarith
      have tt' := tt.trans (div_le_self (by positivity) t1)
      rw [zero,pow_zero,div_one,mul_one]
      exact CradleDeep.coarse W ym yz (dp i) dr vr pu pz' pe.le se nz nz2 (p i.rev) (dp i.rev)
        norm tt'
    have asmall : A*((M:ℝ)*(J/S)) ≤ 1/10^15 := by
      have b : M*J ≤ (M:ℝ)^128*J :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ mr (by norm_num)) jp.le
      rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ sp (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left b ap.le,small,ps,np]
    have ac := hc J jp sj (Nat.pos_of_ne_zero zero)
    dsimp only at ac
    rw [←me] at ac
    have mi : (M:ℤ)=(2:ℤ)^(4*κ l) := by unfold M;push_cast;rfl
    rw [←mi] at ac
    have sm' : 10^6*(M:ℝ)^2*(1000000*(1/(n:ℝ)+M*(J/S))) ≤ e := by
      unfold e;linarith only [sm]
    obtain ⟨r',β,Q,r0,q0,rows,fit'⟩ := ac sm' (U l) uu.ge
    have rev : (⟨n-i.val,by omega⟩ : Fin (n+1))=i.rev := by
      ext;rw [Fin.val_rev];simp
    rw [rev] at q0
    obtain ⟨left,window⟩ := cradle_trial_parity_window mp big s2 nr ps hs X Y
      (P i.val) (P n) loc sh quant repairs (p i) (-e*τ) r' β Q st asmall fit fit'
    obtain ⟨pw,hw,sw⟩ := CradleDeep.major j1 n
    have ht : ((2:ℝ)^(κ l))^4 ≤ 2*(M:ℝ)+1 := by
      rw [←pow_mul,mul_comm (κ l),←me]
      linarith
    rw [mul_one_div,show (10:ℝ)^68=10^8*10^60 by norm_num]
    refine spring_chain_repaired_trial_doubling W ym yz i (dp i) dr vr pu pz'
      (one_le_pow₀ (by norm_num)) (by norm_num : (1:ℝ) ≤ 10^60) pe.le
      (by linarith only [se]) at' nz nz2 mp ht β Q r' r0 G _ pw hw sw
      (fun m h => ⟨(rows m h).1,(rows m h).2.1⟩) norm ?_ ?_
      (fun j hj => ⟨left j hj,core j hj⟩) window
    · rw [q0];exact tail
    intro m h
    exact off _ (rows m h).2.2.1 (rows m h).2.2.2
  change |R (U (L+1))| ≤ _
  apply le_trans _ (show 10^68*e*1024000+2*(10^33*e) ≤ 10^75*e by linarith only [pe])
  rw [←sub_add_cancel (R (U (L+1))) (R (U 0))]
  refine (abs_add_le _ _).trans (add_le_add ?_ origin)
  rw [←sum_range_sub (fun l => R (U l))]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l hl => each l (by
    have := mem_range.mp hl;omega))).trans ?_)
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left total (by positivity)
