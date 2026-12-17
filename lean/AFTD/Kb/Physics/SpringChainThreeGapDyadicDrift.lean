import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainThreeGapTrialDoubling
import AFTD.Kb.Physics.SpringChainTightShiftedWeights
import AFTD.Kb.Physics.SpringChainTightResolventLower
import AFTD.Kb.Physics.CradleThreeGapTrialTail
import AFTD.Kb.Physics.CradleThreeGapParityWindow
import AFTD.Kb.Physics.SpringChainTightTrialComparison
import AFTD.Kb.Physics.SpringChainTightRoundedCarriers
import AFTD.Kb.Physics.SpringChainDeepBandLogBound
import AFTD.Kb.Physics.SpringChainDilatedSpectralData
import AFTD.Kb.Physics.CradleThreeGapResonantScales
import AFTD.Kb.Physics.CradleThreeGapCarrierGrid
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique
import AFTD.Kb.Physics.SpringChainLowBandRounding
import AFTD.Kb.Physics.SpringChainQuadraticSegmentRatios
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Physics.CradleTightArcsineSlopes
import AFTD.Kb.Physics.SpringChainSegmentWaveResidual
import AFTD.Kb.Physics.SpringChainSegmentForms
import AFTD.Kb.Physics.CradleArcsineSlopeControl
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Physics.SpringChainTightReflectedPhase

/-!
# spring_chain_three_gap_dyadic_drift

Topic: classical_mechanics   Node: 2863e7a05fbd

Provenance: helper lemma. OP-3551, uniform component contrast in the inverse problem of arXiv:2008.01685, Sections III–V. Cap three, the central quadratic segment and reflected polynomial comparison.

In the tight quadratic setting with n≥10⁵⁰ and normalized frequencies X,Y, assume the two grids satisfy the listed growth, shift and repair conditions, including the unchanged high band. Assume half-degree energy domination and two-sided comparison within R of the inverse-weighted energies through degree i after a common rescaling z. For 1≤i≤n/2, (10⁶⁰)²2ᴸ≤n² and H at least 10¹²², the cardinal constant and 10⁷³R², the corresponding displacement rows have absolute change of their log ratio at −1/S² and −2^(L+1)/S² at most 10³⁹H³. Here S is the total initial slope for the normalized arcsine phases.
-/

open Finset
set_option maxHeartbeats 2200000
namespace CradleTightWindow
open CradleSmallTurn

lemma turn {M : ℕ} {τ : ℝ} (pm : 1024 ≤ M) {r : ℤ → ℕ}
    (ok : ∀ j ∈ inner M, (r j=0 ∨ r j=1) ∧
      (if r j=0 then h j-2*τ else 2*τ-h j) ≤ 1/(M:ℝ)^4) :
    (∀ j ∈ inner M, rule τ (fun j => r j) j) ∧
    ((inner M).filter (fun j => (r j:ℤ) ≠ step τ j)).card ≤ 1 := by
  have p : (1024:ℝ) ≤ M := by exact_mod_cast pm
  have a := pow_le_pow_left₀ (by norm_num) p 4
  have s : 1/(M:ℝ)^4 ≤ 1/100 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  constructor
  · intro j hj
    obtain ⟨z|z,d⟩ := ok j hj
    · rw [if_pos z] at d
      exact Or.inl ⟨by simp [z],by linarith⟩
    rw [if_neg (by omega : r j ≠ 0)] at d
    exact Or.inr ⟨by simp [z],by linarith⟩
  have near (j) (hj : j ∈ (inner M).filter (fun j => (r j:ℤ) ≠ step τ j)) :
      |(j:ℝ)| ≤ M ∧ |2*τ-h j| ≤ 1/(M:ℝ)^4 := by
    obtain ⟨hj,neq⟩ := mem_filter.mp hj
    have m := mem_Ioo.mp (mem_erase.mp hj).2
    constructor
    · rw [abs_le]
      exact_mod_cast (show -(M:ℤ) ≤ j ∧ j ≤ M from ⟨m.1.le,m.2.le⟩)
    obtain ⟨z|z,d⟩ := ok j hj
    · rw [if_pos z] at d
      have t : 2*τ ≤ h j := le_of_not_gt (fun q => neq (by simp [z,step,q]))
      rw [abs_of_nonpos (sub_nonpos.mpr t)]
      linarith
    rw [if_neg (by omega : r j ≠ 0)] at d
    have t : h j < 2*τ := lt_of_not_ge (fun q => neq (by simp [z,step,not_lt.mpr q]))
    rw [abs_of_nonneg (sub_nonneg.mpr t.le)]
    exact d
  exact card_le_one.mpr fun i hi j hj => CradleTightTurn.close τ _ p
    (near i hi).1 (near j hj).1 (near i hi).2 (near j hj).2
end CradleTightWindow

set_option maxHeartbeats 6200000
set_option maxRecDepth 5000

theorem spring_chain_three_gap_dyadic_drift {n : ℕ} {B : ℝ} {b d : ℕ → ℝ}
    (pn : 10^50 ≤ n) (pb : 20001/20000 ≤ B) (sb : B ≤ 20003/20000)
    (c : CradleSegment.Chain (2*n) b) (g : CradleSegment.Flat n B b) (f : CradleSegment.Profile n b d)
    {u Y m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (mono : StrictMono u) (u0 : u 0=0) (my : StrictMono Y) (y0 : Y 0=0)
    (V : CradleCuts.Spectral (fun j => u j^2) (fun i => d i.val^2)
      (fun i => (CradleSegment.edge b d i.val)^2))
    (W : CradleCuts.Spectral (fun j => Y j^2) m k)
    (i : Fin (n+1)) (pi : 1 ≤ i.val) (si : 2*i.val ≤ n)
    (L : ℕ) {z R H : ℝ} (pz : 0 < z) (pr : 1 ≤ R) (ph : 10^122 ≤ H)
    (big : 256*Real.exp (200200+16*10^8) ≤ H) (br : 10^73*R^2 ≤ H) :
    let X := fun j => u j/((n:ℝ)/100)
    let S := ∑ j ∈ Finset.range n, 2*((n:ℝ)/100/(2*b (2*j+1)))
    let A := 1+(Real.sqrt 2-1)/8
    (10^60)^2*2^L ≤ (n:ℝ)^2 →
    (∀ j, (j.val:ℝ) ≤ n*X j ∧ n*X j ≤ 1000*j.val) →
    (∀ j, (j.val:ℝ) ≤ n*Y j ∧ n*Y j ≤ 1000*j.val) →
    (∀ j, |X j| ≤ 800) →
    (∀ j, |S*(Y j-X j)| ≤ 4) →
    (∀ j, 1/10^25 ≤ Y j → Y j=X j) →
    (∀ p : Polynomial ℝ, 2*p.natDegree ≤ n →
      z*(∑ j, W.p j*(p.eval (Y j^2))^2) ≤ R*(∑ j, V.p j*(p.eval (X j^2))^2)) →
    (∀ a : ℝ, 0<a → ∀ p : Polynomial ℝ, p.natDegree ≤ i.val →
      let U := ∑ j, V.p j/(X j^2+a)*p.eval (X j^2)^2
      let Z := z*(∑ j, W.p j/(Y j^2+a)*p.eval (Y j^2)^2)
      Z ≤ R*U ∧ U ≤ R*Z) →
    (∀ (F : ℕ → Fin (n+1)) (h k L : ℕ) (t : ℝ),
      h ≤ 1 → 1 ≤ L → 0 ≤ t → t ≤ 1/10^50 →
      A*(10^19*(1/(n:ℝ)+t)+8*t^2*L) ≤ 1/Real.sqrt L →
      (∀ l ∈ Finset.Ico k (k+L), (F l).val=2*l+h ∧ 0 < (F l).val ∧ X (F l) ≤ t) →
      ∃ s v : ℕ → ℝ,
        let I := Finset.Ico k (k+L)
        (∀ l ∈ I, -1/2 ≤ s l ∧ s l < 1/2) ∧
        (∀ l ∈ I, |v l| ≤ 3/2) ∧
        ((I.filter (fun l => v l ≠ s l)).card:ℝ) ≤ 10^25*Real.sqrt L ∧
        (∀ α γ : ℝ, -1/2 ≤ α → α ≤ γ → γ ≤ 1/2 →
          |((I.filter (fun l => α ≤ s l ∧ s l < γ)).card:ℝ) -
            (γ-α)*L| ≤ 8000*Real.sqrt L) ∧
        ∀ l ∈ I, (∃ z : ℤ, A*S*X (F l)=Real.pi*((F l).val+2*(z:ℝ)+2*v l)) ∧
          S*(Y (F l)-X (F l))= -(2*Real.pi*(1/A)*v l)) →
    ∃ p : Polynomial ℝ, p.natDegree ≤ i.val ∧ (∀ j, p.eval (X j^2)=V.v i j) ∧
      ∀ q : Polynomial ℝ, q.natDegree ≤ i.val → (∀ j, q.eval (Y j^2)=W.v i j) →
        let U := fun l : ℕ => (2:ℝ)^l/S^2
        |Real.log (p.eval (-(U (L+1)))/q.eval (-(U (L+1)))) -
          Real.log (p.eval (-(U 0))/q.eval (-(U 0)))| ≤ 10^39*H^3 := by
  intro X S A cap loc yloc top sh fixed mom cmp repairs
  have pn' : 10^21 ≤ n := by omega
  have nr : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have np : 0 < (n:ℝ) := by linarith
  have lp : 0 < (n:ℝ)/100 := by positivity
  have pa : 1 ≤ A := by linarith only [(show 21/20 ≤ A from CradleSmallTurn.ap.1)]
  have sa : A ≤ 2 := by linarith only [(show A ≤ 11/10 from CradleSmallTurn.ap.2)]
  have rp : 0 < R := by linarith
  have hp : 1 ≤ H := by linarith
  have pd := f.pos 0 (by omega)
  let a := fun j => (n:ℝ)/100/(2*b (2*j+1))
  let P := fun (h : ℕ) (x : ℝ) => ∑ j ∈ range h, 2*Real.arcsin (a j*x)
  let D := fun h => ∑ j ∈ range h, 2*a j
  let τ := D i.val/S
  let e := 1/A
  have ha := (spring_chain_tight_reflected_phase pn' pb sb c g).1
  have l := cradle_tight_arcsine_slopes a ha n le_rfl
  have ps := l.1
  have hs := l.2.1
  change (n:ℝ)/200 ≤ CradleSlope.slope a n 0 at ps
  change CradleSlope.slope a n 0 ≤ 2*n at hs
  rw [CradleSlope.zero] at ps hs
  change (n:ℝ)/200 ≤ S at ps
  change S ≤ 2*n at hs
  have sp : 0 < S := by linarith
  have pt : 0 ≤ τ ∧ τ ≤ 1 := by
    obtain ⟨h,l,_⟩ := CradleTightPrefix.intervals a ha i.val (by omega)
    exact ⟨div_nonneg h sp.le,(div_le_one sp).mpr l⟩
  have high : 32*2^L ≤ S^2 := by
    linarith only [cap,pow_le_pow_left₀ (by positivity) ps 2,pow_pos (by norm_num : (0:ℝ)<2) L]
  have um := CradleLowPick.square u0 mono
  have ym := CradleLowPick.square y0 my
  have yz : Y 0^2=0 := by simp [y0]
  have py (j) : 0 ≤ Y j := by simpa [y0] using my.monotone (Fin.zero_le j)
  let w := fun j => d 0^2*V.p j
  have pw (j) : 0 ≤ w j := mul_nonneg (sq_nonneg _) (V.pp j).le
  let z' := d 0^2*z/(10^13*R)
  have pz' : 0 < z' := by unfold z';positivity
  have cmpw := spring_chain_tight_shifted_weights pn pb sb c g f mono u0 V py
    (fun j => (mul_pos pz (W.pp j)).le) pr fixed (by
      intro p dp
      simpa only [mul_sum,←mul_assoc] using mom p dp)
  dsimp only at cmpw
  have ew (j) : d 0^2*(z*W.p j)/(10^13*R)=z'*W.p j := by unfold z';ring
  simp_rw [ew] at cmpw
  obtain ⟨p,κ,dp,vp,_,total,act⟩ := spring_chain_tight_rounded_carriers pn' pb sb c g f
    um.injective u0 V i.val pi si L high
  refine ⟨p i,dp i,vp i,?_⟩
  intro q dq vq U
  obtain ⟨sw,pl,pe,quant⟩ := spring_chain_tight_trial_data pn pb sb c g f mono u0 V i si (p i) (dp i) (vp i)
  have ex : ∃ V' : CradleCuts.Spectral (fun j => X j^2) (fun i => d i.val^2)
      (fun i => (1/((n:ℝ)/100))^2*(CradleSegment.edge b d i.val)^2), V'.p=V.p ∧ V'.v=V.v := by
    have eq : (fun j => X j^2)=(fun j => (1/((n:ℝ)/100)*u j)^2) := by funext j; unfold X; ring
    rw [eq]
    exact (spring_chain_dilated_spectral_data V (1/((n:ℝ)/100)) (by positivity))
  obtain ⟨V',ep,ev⟩ := ex
  have vp' (j) : (p i).eval (X j^2)=V'.v i j := by rw [ev];exact vp i j
  have nonzero (t : ℝ) (pt : 0 < t) : (p i).eval (-t) ≠ 0 :=
    CradleDeep.nz V' (fun _ => sq_nonneg _) (dp i) vp' pt
  let F (l : ℕ) := Real.log ((p i).eval (-(U l))/q.eval (-(U l)))
  have each (l : ℕ) (hl : l ≤ L) :
      |F (l+1)-F l| ≤ 10^32*H^3*(1/2^(κ l)) := by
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
    have lev := cradle_three_gap_scale_budget nr pa sa ps hs lo hi hl cap jp sj
    dsimp only at lev
    rw [←me] at lev
    obtain ⟨bigJ,small,st,sm,fit⟩ := lev
    have m8 := le_self_pow₀ mr (by norm_num : (128:ℕ) ≠ 0)
    have mj := m8.trans bigJ
    have s1 : 10^60*(M:ℝ)*J ≤ n := by
      linarith only [small,mul_le_mul_of_nonneg_right m8 jp.le]
    have s2 : (M:ℝ)*J ≤ n := by linarith only [s1,np]
    have s3 : 10^60*J ≤ n := by linarith only [s1,mul_le_mul_of_nonneg_right mr jp.le]
    have uu : U l=(J/S)^2 := by unfold U;rw [div_pow,sj]
    have ud : U (l+1)=2*U l := by unfold U;rw [pow_succ];ring
    have pu : 0 < U l := by rw [uu];positivity
    have en := spring_chain_tight_resolvent_lower pn pb sb c g f mono u0 V i si ps hs j1 s3
      (fun j => (loc j).2)
    have tests := spring_chain_tight_trial_comparison V' W (fun _ => sq_nonneg _)
      (fun _ => sq_nonneg _) i (dp i) vp' dq vq pz pr (sq_pos_of_pos pd) br (div_pos jp sp)
      (by rw [ep];exact cmp) (by rw [ep,ev];exact en)
    dsimp only at tests
    rw [←uu] at tests
    unfold F
    rw [ud,mul_one_div]
    by_cases zero : κ l=0
    · rw [zero,pow_zero,div_one]
      exact tests.2.trans (by linarith only [le_self_pow₀ hp (by decide : (3:ℕ) ≠ 0),hp])
    have ac := hc J jp sj (Nat.pos_of_ne_zero zero)
    dsimp only at ac
    rw [←me] at ac
    have mi : (M:ℤ)=(2:ℤ)^(4*κ l) := by unfold M;push_cast;rfl
    rw [←mi] at ac
    have pM : 1024 ≤ M := by exact_mod_cast ac.1
    have sm' : 10^6*(M:ℝ)^2*(10^16*(1/(n:ℝ)+M*(J/S))) ≤ e := by
      unfold e;linarith only [sm]
    obtain ⟨r,β,Q,r0,q0,b0,tol,rows,fit'⟩ := ac.2 sm' (U l) uu.ge
    have it (m) (h : m ∈ CradleSmallTurn.inner M) :
        m ∈ Icc (-(M:ℤ)) (M:ℤ) ∧ m ≠ 0 := by
      obtain ⟨u,v⟩ := mem_erase.mp h
      obtain ⟨s,t⟩ := mem_Ioo.mp v
      exact ⟨mem_Icc.mpr ⟨s.le,t.le⟩,u⟩
    obtain ⟨ok,exc⟩ := CradleTightWindow.turn (τ:=τ) (r:=r) pM (by
      intro m h
      obtain ⟨hm,h0⟩ := it m h
      exact ⟨((rows m hm).2.1).imp And.left And.left,(tol m hm h0).2⟩)
    have eqt : -e*τ= -τ/CradleSmallTurn.A := by change -(1/A)*τ= -τ/A;ring
    obtain ⟨left,window⟩ := cradle_three_gap_parity_window mp bigJ s2 nr ps hs X Y
      (P i.val) (P n) loc yloc sh quant repairs (p i) (-e*τ) r β Q st fit fit' pa
    rw [eqt] at window
    obtain ⟨pwt,hwt,swt⟩ := CradleDeep.major j1 n
    have ht : ((2:ℝ)^(κ l))^4 ≤ 2*(M:ℝ)+1 := by
      rw [←pow_mul,mul_comm (κ l),←me]
      linarith
    have tails := cradle_three_gap_trial_tail nr ps hs mr mj s1 X Y w (fun j => z'*W.p j)
      pw (fun j => (mul_pos pz' (W.pp j)).le) yloc cmpw.1 cmpw.2
    dsimp only at tails
    simp_rw [←mul_assoc (J/S) z',←uu] at tails
    refine spring_chain_three_gap_trial_doubling W ym yz i (dp i) dq vq pu
      (mul_pos (div_pos jp sp) pz') (one_le_pow₀ (by norm_num)) hp big pt.1 pt.2
      (nonzero _ pu) (nonzero _ (by positivity)) (by omega) ht β Q r ok exc b0
      (fun m h => (tol m (it m h).1 (it m h).2).1) G _ pwt hwt
      (swt.trans (by linarith only [ph])) (fun m h => (rows m h).2.1) tests.1 tests.2
      ((tails.2 (p i) pl pe).trans (div_le_div_of_nonneg_right ph (by positivity))) ?_
      (fun j hj => ⟨left j hj,tails.1 j hj⟩) window
    intro m h
    obtain ⟨a1,a2⟩ := (rows m h).2.2
    exact (tails.2 (Q m) a1 (CradleTightScale.energy pw sw (Q m) a1 a2 top)).trans
      (div_le_div_of_nonneg_right ph (by positivity))
  change |F (L+1)-F 0| ≤ _
  rw [←sum_range_sub F]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun l hl => each l (by
    have := mem_range.mp hl;omega))).trans ?_)
  rw [←mul_sum]
  linarith only [mul_le_mul_of_nonneg_left total (show 0 ≤ 10^32*H^3 by positivity)]
