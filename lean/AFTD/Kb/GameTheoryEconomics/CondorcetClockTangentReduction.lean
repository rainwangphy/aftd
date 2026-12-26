import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentTail
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuarticPrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveReduction
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementContinuous
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCharge
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementChords
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentChord

/-!
# condorcet_clock_tangent_reduction

Topic: social_choice   Node: 91771bb3c115

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

Fix 1/5 ≤ q < 1. If a tangent price exists at every admissible common observation, fast mass above the cutoff, and branch for this q, the private drift is nonnegative at all observations of time q. A price pays the ordered retirement kernel with a centered linear term and three quartics in the common duration, and passes terminal tests on triples of eight private moment rows.
-/

namespace ClockTangent
open ClockEcho ClockFive ClockExit ClockPrivate ClockCurve Finset
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 22000

structure Price (q C Y w : ℝ) (br : Bool) where
  γ : ℝ
  θ : ℝ
  stay : ℝ
  t : ℝ
  U : ℝ
  p₀ : ℝ
  p₁ : ℝ
  p₂ : ℝ
  G : Plane
  P : Plane
  H₀ : Plane
  H₁ : Plane
  H₂ : Plane
  norm : |γ| ≤ 2
  sign : 0 ≤ K w*cap w+J w*w*(1-γ)
  mix0 : 0 ≤ θ
  mix1 : θ ≤ 1
  stay0 : 0 ≤ stay
  stay1 : stay ≤ 2/5
  pos : 0 < t
  lim : t < 1
  joint : line (dg q) (tilt q) U = seam t U
  safe : ∀ a ∈ corners q t U, band q a
  gap₀ : offer (elapsed q) Y 1 (-(2/3)) (1/6) p₀
  gap₁ : offer (elapsed q) Y 0 (2/3) (-(1/3)) p₁
  gap₂ : offer (elapsed q) Y 0 0 (1/6) p₂
  linG : straight G
  lin₀ : straight H₀
  lin₁ : straight H₁
  lin₂ : straight H₂
  cycG : cycles G
  cycP : cycles P
  cyc₀ : cycles H₀
  cyc₁ : cycles H₁
  cyc₂ : cycles H₂
  swG : ∀ a b c, G a b c = G b a c
  swP : ∀ a b c, P a b c = P b a c
  sw₀ : ∀ a b c, H₀ a b c = H₀ b a c
  sw₁ : ∀ a b c, H₁ a b c = H₁ b a c
  sw₂ : ∀ a b c, H₂ a b c = H₂ b a c
  plus₀ : ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ s ∈ corners q t U, 0 ≤ H₀ a b s
  plus₁ : ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ s ∈ corners q t U, 0 ≤ H₁ a b s
  plus₂ : ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ s ∈ corners q t U, 0 ≤ H₂ a b s
  ordered : ∀ (v : ℝ) (a b s : Row), 0 ≤ v → v ≤ 1 → pin a → pin b → pin s → a 1 ≤ b 1 → b 1 ≤ s 1 →
    kernel Y γ (elapsed q*v) (elapsed q*a 1) (elapsed q*b 1) (elapsed q*s 1) (elapsed q)+77/1000000000000 ≤
      G a b s+(v-(1-Y)/elapsed q)*P a b s+ClockCurve.left p₀ v*H₀ a b s+
        ClockCurve.middle p₁ v*H₁ a b s+ClockCurve.right p₂ v*H₂ a b s
  terminal : ∀ a ∈ corners q t U, ∀ b ∈ corners q t U, ∀ s ∈ corners q t U,
    0 ≤ pay q C Y w ((Y-C)/Y) (credit w γ br) (delta br) θ
      (ClockWait.area Y (min C ClockMean.L) stay) G a b s

def prices (q : ℝ) : Prop :=
  ∀ (Y C w : ℝ) (br : Bool), ClockGuard.bound q ≤ Y → Y ≤ 1 → 0 ≤ C → C ≤ Y →
    Y-C ≤ ClockEcho.cap (1-Y) → (Y-C)/(1-elapsed q) ≤ (1-Y)/elapsed q →
    min (6/25) ((elapsed q+1/500)/(29/10)) ≤ w → w ≤ 21/50 → Nonempty (Price q C Y w br)
lemma price_atom {q Y C w : ℝ} {br : Bool} (p : Price q C Y w br)
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (yl : 1/2 ≤ Y) (eq : elapsed q = 1-(1-h)^n) (d a b c : ℕ) :
    cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h a) (ClockExit.atom h b) (ClockExit.atom h c) ≤
      p.G (atomRow h n a) (atomRow h n b) (atomRow h n c) +
      (ratio h n d-(1-Y)/elapsed q)*p.P (atomRow h n a) (atomRow h n b) (atomRow h n c)+
      ClockCurve.left p.p₀ (ratio h n d)*p.H₀ (atomRow h n a) (atomRow h n b) (atomRow h n c)+
      ClockCurve.middle p.p₁ (ratio h n d)*p.H₁ (atomRow h n a) (atomRow h n b) (atomRow h n c)+
      ClockCurve.right p.p₂ (ratio h n d)*p.H₂ (atomRow h n a) (atomRow h n b) (atomRow h n c) := by
  let s := atomRow h n
  let R (i j k : ℕ) := cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) ≤
    p.G (s i) (s j) (s k) + (ratio h n d-(1-Y)/elapsed q)*p.P (s i) (s j) (s k)+
      ClockCurve.left p.p₀ (ratio h n d)*p.H₀ (s i) (s j) (s k)+
      ClockCurve.middle p.p₁ (ratio h n d)*p.H₁ (s i) (s j) (s k)+
      ClockCurve.right p.p₂ (ratio h n d)*p.H₂ (s i) (s j) (s k)
  have cyc (i j k : ℕ) : R i j k → R j k i := by
    unfold R
    rw [cost_cycle h n Y _ _ (ClockExit.atom h i),p.cycG (s i),p.cycP (s i),p.cyc₀ (s i),p.cyc₁ (s i),p.cyc₂ (s i)]
    exact id
  have fl (i j k : ℕ) : R i j k → R j i k := by
    have flip : cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h i) (ClockExit.atom h j) (ClockExit.atom h k) =
        cost h n Y p.γ (ClockExit.atom h d) (ClockExit.atom h j) (ClockExit.atom h i) (ClockExit.atom h k) := by
      refine sum_congr rfl fun l _ => ?_
      dsimp only [inst,ClockPrivate.I,ClockPrivate.A,ClockPrivate.B]
      ring
    unfold R
    rw [flip,p.swG (s i),p.swP (s i),p.sw₀ (s i),p.sw₁ (s i),p.sw₂ (s i)]
    exact id
  have h1 : h < 1 := by linarith
  have sorted (i j k : ℕ) (ij : i ≤ j) (jk : j ≤ k) : R i j k := by
    have e := ratio_box hp h1 hn d
    have m := p.ordered _ _ _ _ e.1 e.2.1 (pinned hp h1 hn i)
      (pinned hp h1 hn j) (pinned hp h1 hn k) (increasing hp h1 hn ij)
      (increasing hp h1 hn jk)
    have zp := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr h1).le (show 1-h<1 by linarith) hn.ne')
    have u (l) : elapsed q*ratio h n l = stamp h n l := by
      rw [eq,ClockExit.ratio,mul_div_cancel₀ _ zp.ne']
    have v (l) : elapsed q*atomRow h n l 1 = stamp h n l := u l
    rw [u,v,v,v] at m
    have c0 := condorcet_clock_retirement_continuous h hp h1 _ _ yl p.norm d i j k n ij jk
    rw [← eq] at c0
    change _ ≤ _
    linarith only [hs,c0,m]
  change R a b c
  rcases le_total a b with ab|ba
  · rcases le_total b c with bc|cb
    · exact sorted a b c ab bc
    · rcases le_total a c with ac|ca
      · exact cyc _ _ _ (fl _ _ _ (sorted a c b ac cb))
      · exact cyc _ _ _ (sorted c a b ca ab)
  · rcases le_total a c with ac|ca
    · exact fl _ _ _ (sorted b a c ba ac)
    · rcases le_total b c with bc|cb
      · exact cyc _ _ _ (cyc _ _ _ (sorted b c a bc ca))
      · exact fl _ _ _ (cyc _ _ _ (sorted c b a cb ba))


end
end ClockTangent

open ClockFive ClockTangent ClockExit ClockPrivate Finset
set_option maxHeartbeats 9000000
set_option maxRecDepth 28000

theorem condorcet_clock_tangent_reduction
    (q : ℝ) (ql₀ : 1/5 ≤ q) (qt : q < 1) (rules : ClockTangent.prices q)
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (e : ClockEcho.elapsed q = 1-(1-h)^k)
    (x z : ℕ → Fin 4 → ℝ)
    (start : ∀ i, x 0 i = 1)
    (bounds : ∀ j ≤ n, ∀ i, 1 - ClockReserve.cap ≤ x j i ∧ x j i ≤ 1 ∧
      0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i - z j i ≤ ClockReserve.allowed (1 - x j i))
    (inactive : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (nextTick : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    let W := ClockReserve.fast h x z n + ∏ i, x n i
    let B := (1-ClockReserve.target)^4
    let p := max ((ClockReserve.target-249/1000*B)/W) ((ClockReserve.target-B)/(W-B))
    let L := ClockReserve.fast h x z k
    let w := p*L
    let y := 1-w-ClockReserve.allowed w
    let J := 4*((1-w)^2+(1-w)*y+y^2)-56/25
    let K := (1-w)^2+2*(1-w)*y+3*y^2
    let P := fun i => x i 1*x i 2*x i 3
    let Q := fun i => z i 1*z i 2*z i 3
    let E := P k-Q k
    let input := fun i : Fin 4 =>
      ClockPrivate.Stream.mk (fun j => x j i) (fun j => z j i)
    let T := fun i => P i-ClockPrivate.I (input 1) (input 2) (input 3) i
    let I := ClockPrivate.total h k (input 1) (input 2) (input 3)
    let M := ∑ j ∈ Finset.range k, h*z j 0*(T j-Q j)
    let r := (x k 0-z k 0)/x k 0
    0 ≤ K*(ClockReserve.allowed w/p-E)+J*(L-I-M/x k 0) +
      r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k) := by
  intro W B0 p F w y J K P Q E input T I M r
  have ql : 0 < q := by linarith
  obtain ⟨dp,zp,zu,sp,eq1,eq2⟩ := ClockFive.limits ql qt
  by_cases low : w ≤ 6/25 ∧ 29/10*w-1/500 ≤ 1-(1-h)^k
  · exact condorcet_clock_private_cutoff h pos small n k kn x z start bounds inactive nextTick low.1 low.2
  have wl : min (6/25) ((ClockEcho.elapsed q+1/500)/(29/10)) ≤ w := by
    by_contra! g
    rw [lt_min_iff,lt_div_iff₀ (by norm_num)] at g
    exact low ⟨by linarith [g.1],by rw [← e]; linarith [g.2]⟩
  have kp : 0 < k := by
    by_contra! hk
    rw [show k = 0 by omega,pow_zero] at e
    linarith
  obtain ⟨minw,fn,fhi,lo,_⟩ := condorcet_clock_observation h pos small n k kn
    x z start bounds inactive nextTick
  obtain ⟨pp,wp,wh,_,br,sat⟩ := condorcet_clock_retained_parameters W F minw fn fhi
  change 0 < p at pp
  change 0 ≤ w at wp
  change w ≤ 21/50 at wh
  change p*(W-ClockEcho.delta br) = ClockQuad.β-ClockEcho.cut br at sat
  have h1 : h < 1 := by linarith
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have xl (i) : 29/50 ≤ x k i := by
    have a := (bds k le_rfl i).1
    unfold ClockReserve.cap at a
    linarith only [a]
  have xu (i) := (bds k le_rfl i).2.1
  have rate (j) (hj : j ≤ k) (i) : x j i-z j i ≤ ClockEcho.cap (1-x j i) := by
    rw [← allowed_eq]
    exact (bds j hj i).2.2.2.2
  have step (i) (j) (hj : j < k) : x j i-h*ClockEcho.cap (1-x j i) ≤ x (j+1) i := by
    rw [nextTick j (hj.trans_le kn) i]
    linarith [mul_le_mul_of_nonneg_left (rate j hj.le i) pos.le]
  have val (i) : ClockPrivate.valid h k (input i) :=
    ⟨start i,fun j hj => ⟨(bds j hj i).2.2.1,(bds j hj i).2.2.2.1,(bds j hj i).2.1⟩,
      fun j hj => inactive j (hj.trans_le kn) i,fun j hj => nextTick j (hj.trans_le kn) i⟩
  choose a law using fun i => condorcet_clock_retirement_distribution h pos h1 k (input i) (val i)
  let t (i) := means h k (a i)
  have ok (i) := condorcet_clock_retirement_five h pos h1 k kp (input i) (a i) (law i)
    q ql qt e (xl i) (rate k le_rfl i)
  have was (i) : X q (t i) = x k i := by
    have v : (t i) 1 = (1-x k i)/ClockEcho.elapsed q := (ok i).1
    rw [X,v,mul_div_cancel₀ _ zp.ne',sub_sub_cancel]
  have off (i) : ClockFive.B q (t i) = z k i := by
    have v : (t i) 2 = (x k i-z k i)/(1-ClockEcho.elapsed q) := (ok i).2.1
    rw [ClockFive.B,was,v,mul_div_cancel₀ _ (sub_pos.mpr zu).ne',sub_sub_cancel]
  have floor (i) : ClockMean.L ≤ x k i := by unfold ClockMean.L; linarith only [xl i]
  have lowx (i) : ClockGuard.bound q ≤ x k i :=
    condorcet_clock_quintic_floor h k (fun j => x j i) pos small (start i) (fun j hj => (bds j hj i).2.1)
      (step i) q ql₀ qt.le (by rw [← e]; exact eq1)
  have past : (x k 0-z k 0)/(1-ClockEcho.elapsed q) ≤ (1-x k 0)/ClockEcho.elapsed q := by
    have v := condorcet_clock_retirement_moments h pos h1 k kp (input 0) (a 0) (law 0)
    rw [e,sub_sub_cancel]
    change (x k 0-z k 0)/(1-h)^k ≤ (1-x k 0)/(1-(1-h)^k)
    have v1 : 0 ≤ mean k (a 0) (bendMass h k) := v.2.2.1
    have v2 : mean k (a 0) (bendMass h k) ≤ (1-x k 0)/(1-(1-h)^k)-(x k 0-z k 0)/(1-h)^k := v.2.2.2.1
    exact sub_nonneg.mp (v1.trans v2)
  obtain ⟨s⟩ := rules (x k 0) (z k 0) w br (lowx 0) (xu 0) (bds k le_rfl 0).2.2.1 (bds k le_rfl 0).2.2.2.1
    (rate k le_rfl 0) past wl wh

  have hull (i) : filled (corners q s.t s.U) (t i) := by
    have m := condorcet_clock_retirement_moments h pos h1 k kp (input i) (a i) (law i)
    have v₀ : 0 ≤ t i 2 := by
      have a₂ : t i 2 = (x k i-z k i)/(1-ClockEcho.elapsed q) := (ok i).2.1
      rw [a₂]
      exact div_nonneg (sub_nonneg.mpr (bds k le_rfl i).2.2.2.1) (sub_nonneg.mpr zu.le)
    have n₀ : 0 ≤ t i 3 := m.2.2.1
    have a₁ : t i 1 = (1-(input i).a k)/(1-(1-h)^k) := m.1
    have a₂ : t i 2 = ((input i).a k-(input i).b k)/(1-h)^k := m.2.1
    have na : t i 3 ≤ t i 1-t i 2 := by rw [a₁,a₂]; exact m.2.2.2.1
    have nt : t i 3 ≤ ClockTangent.plane s.t (t i 1) (t i 2) := by
      rw [a₁,a₂]; exact m.2.2.2.2 _
    have t0 : t i 0 = 1 := by
      change mean k (a i) (fun _ => 1) = 1
      exact const_mean (law i).mass 1
    have ob : obs (t i 1) (t i 2) (t i 3) (t i 4) = t i := by
      funext j; fin_cases j
      · exact t0.symm
      all_goals rfl
    have bound : ClockGuard.bound q ≤ 1-ClockEcho.elapsed q*t i 1 := by
      change ClockGuard.bound q ≤ X q (t i)
      rw [was]; exact lowx i
    have rate' : (1-ClockEcho.elapsed q)*t i 2 ≤ ClockEcho.cap (ClockEcho.elapsed q*t i 1) := by
      have ex : ClockEcho.elapsed q*t i 1 = 1-x k i := by
        have eq := was i
        unfold X at eq
        linarith only [eq]
      have eb : (1-ClockEcho.elapsed q)*t i 2 = x k i-z k i := by
        have eq := off i
        rw [ClockFive.B,was] at eq
        linarith only [eq]
      rw [ex,eb]
      exact rate k le_rfl i
    have v := inside ql₀ qt s.pos s.lim s.joint _ _ _ (t i 4) v₀ (sub_nonneg.mp (n₀.trans na))
      bound rate' n₀ na nt
    rw [ob] at v
    exact v
  have price : I+M/x k 0-s.γ*F ≤ s.G (t 1) (t 2) (t 3) := by
    refine (cost_id h k x z s.γ).symm.le.trans ?_
    have m0 : mean k (a 0) (fun i => ratio h k i-(1-x k 0)/ClockEcho.elapsed q) = 0 := by
      rw [mean_minus,const_mean (law 0).mass,e,
        (condorcet_clock_retirement_moments h pos h1 k kp (input 0) (a 0) (law 0)).1,sub_self]

    have px := condorcet_clock_quartic_price h pos small k kp (input 0) (a 0) (law 0) (x k 0)
      (ClockEcho.elapsed q) rfl e (by linarith [xl 0]) (fun j hj => (bds j hj 0).2.1) (step 0)
    have m₀ := px 1 (-(2/3)) (1/6) _ (by norm_num) (by norm_num) (by norm_num) s.gap₀
    have m₁ := px 0 (2/3) (-(1/3)) _ (by norm_num) (by norm_num) (by norm_num) s.gap₁
    have m₂ := px 0 0 (1/6) _ (by norm_num) (by norm_num) (by norm_num) s.gap₂
    rw [← triple_mean h k (a 1) (a 2) (a 3) s.G s.cycG s.linG]
    refine condorcet_clock_retirement_transfer h k (x k 0) s.γ (input 0) (input 1) (input 2) (input 3)
      (a 0) (a 1) (a 2) (a 3) (law 0) (law 1) (law 2) (law 3) _ _ _ _ m0 m₀ m₁ m₂ _
      (fun i j l => s.P (atomRow h k i) (atomRow h k j) (atomRow h k l))
      (fun i j l => s.H₀ (atomRow h k i) (atomRow h k j) (atomRow h k l))
      (fun i j l => s.H₁ (atomRow h k i) (atomRow h k j) (atomRow h k l))
      (fun i j l => s.H₂ (atomRow h k i) (atomRow h k j) (atomRow h k l)) ?_ ?_ ?_ ?_
    · rw [triple_mean h k (a 1) (a 2) (a 3) s.H₀ s.cyc₀ s.lin₀]
      exact linear_fill s.lin₀ s.cyc₀ s.plus₀ (hull 1) (hull 2) (hull 3)
    · rw [triple_mean h k (a 1) (a 2) (a 3) s.H₁ s.cyc₁ s.lin₁]
      exact linear_fill s.lin₁ s.cyc₁ s.plus₁ (hull 1) (hull 2) (hull 3)
    · rw [triple_mean h k (a 1) (a 2) (a 3) s.H₂ s.cyc₂ s.lin₂]
      exact linear_fill s.lin₂ s.cyc₂ s.plus₂ (hull 1) (hull 2) (hull 3)

    · intro m _ i _ j _ l _
      exact price_atom s h pos small k kp (by linarith [xl 0]) e m i j l
  have fp := condorcet_clock_tangent_tail h pos small n k kn x z s.stay s.stay0 s.stay1
    bounds inactive nextTick s.θ s.mix0 s.mix1 (fun d he => (lo d he).2)
  have cg : 0 ≤ credit w s.γ br := div_nonneg s.sign (ClockEcho.budget br wh).le
  have budgetOk := condorcet_clock_tangent_budget q (z k 0) (x k 0) w r (credit w s.γ br)
    (ClockEcho.delta br) s.θ (ClockWait.area (x k 0) (min (z k 0) ClockMean.L) s.stay)
    s.G (corners q s.t s.U) (floor 0) (xu 0) (bds k le_rfl 0).2.2.2.1 cg s.mix0 s.mix1
    s.linG s.cycG s.safe s.terminal (hull 1) (hull 2) (hull 3)
  simp only [pay,was,off,charge] at budgetOk
  have jk : J = ClockEcho.J w ∧ K = ClockEcho.K w := by
    unfold J K y
    rw [allowed_eq]
    exact ⟨rfl,rfl⟩
  let sig := r*(28/25*(4/5*(T k-Q k)-4/25*E)-(4/5+13/10*w)*Q k)
  have jn := (ClockEcho.gains w wp wh).1
  have a0 : 0 ≤ credit w s.γ br*(W-F-ClockEcho.delta br) - ClockEcho.K w*E + sig -
      ClockEcho.J w*(I+M/x k 0-s.γ*F) := by
    have te : T k = ClockEcho.joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) :=
      ClockEcho.trigger_repr x z k
    unfold sig E
    rw [te]
    unfold P Q
    linarith only [budgetOk,mul_le_mul_of_nonneg_left fp cg,mul_le_mul_of_nonneg_left price jn]
  have a1 := condorcet_clock_private_charge W F (I+M/x k 0) p w s.γ E sig (W-F) br
    pp wh rfl sat le_rfl s.sign
  rw [mul_div_right_comm] at a1
  have a2 := a0.trans a1
  rw [jk.1,jk.2,allowed_eq,sub_sub F I]
  exact a2
