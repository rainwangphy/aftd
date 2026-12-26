import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFivePrice
import AFTD.Kb.GameTheoryEconomics.CondorcetClockFiveBudget
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCharge
import AFTD.Kb.GameTheoryEconomics.CondorcetClockObservation
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadPerspective

/-!
# condorcet_clock_five_reduction

Topic: social_choice   Node: e775a08d43ee

Provenance: helper lemma. Serves OP-4157 (IN-2737). See state/campaigns/condorcet_four_tools/clock_five.md, experiment 78024.

Conditional result. Suppose that for every time parameter q in (0,1/5], every admissible common survival and readiness, every fast mass w in [.24,.42] and both retention branches there is a price rule, that is a multiplier and two symmetric trilinear prices satisfying the ordered inequality and the terminal budget at triples of the five moment vectors. Then the private drift inequality of condorcet_clock_private_drift holds at every observation whose geometric time is the value at some q in (0,1/5]. The hypothesis on price rules is not proved here.
-/

namespace ClockFive
open ClockExit ClockEcho ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000

def covers : Prop :=
  ∀ (q Y w u : ℝ) (br : Bool), 0 < q → q ≤ 1/5 → 29/50 ≤ Y → Y ≤ 1 →
    6/25 ≤ w → w ≤ 21/50 → 0 ≤ u → u ≤ top q Y →
    u/(1-elapsed q) ≤ (1-Y)/elapsed q → Nonempty (Rule q Y w (u/Y) br)

lemma large_time (q : ℝ) (l : 0 < q) (u : q ≤ 1/5) :
    7/10 ≤ elapsed q := by
  apply (le_div_iff₀ (limits l (by linarith)).1).mpr
  unfold dg
  nlinarith [mul_nonneg l.le (sub_nonneg.mpr u)]

lemma allowed_eq (u : ℝ) : ClockReserve.allowed u = cap u := by
  unfold ClockReserve.allowed ClockReserve.cap cap ClockQuad.H
  ring

lemma fee_bound (x : Fin 4 → ℝ) (S : ℝ)
    (fee : ClockMean.fee x 0 + (∏ _i : Fin 4, ClockMean.sc 0) *
      ClockMean.correction (ClockMean.res 0 x) ≤ S + 1/50000000) :
    x 0*(x 1*x 2*x 3)-loss (x 0) (x 1) (x 2) (x 3)-21/1000000000 ≤ S := by
  have sc : ClockMean.sc 0 = 1 := by norm_num [ClockMean.sc]
  have res : ClockMean.res 0 x = x := by ext i; simp [ClockMean.res,sc]
  have av : ClockMean.avg x = (x 0+x 1+x 2+x 3)/4 := by
    simp [ClockMean.avg,Fin.sum_univ_succ]
    <;> ring
  have corr : ClockMean.R (ClockMean.avg x) 1 - ClockMean.correction x =
      loss (x 0) (x 1) (x 2) (x 3) := by
    simp only [ClockMean.correction,ClockMean.spread,ClockMean.varWeight,av,loss,
      ClockMean.strength]
    simp [Fin.sum_univ_succ]
    <;> ring
  simp only [ClockMean.fee,Pi.zero_apply,sc,prod_const_one,one_mul,res,ClockMean.four] at fee
  linarith only [fee,corr]

lemma cost_id (h : ℝ) (k : ℕ) (x z : ℕ → Fin 4 → ℝ) (g : ℝ) :
    let input := fun i : Fin 4 => Stream.mk (fun j => x j i) (fun j => z j i)
    let I := total h k (input 1) (input 2) (input 3)
    let T := fun j => x j 1*x j 2*x j 3 - ClockPrivate.I (input 1) (input 2) (input 3) j
    let M := ∑ j ∈ range k, h*z j 0*(T j-z j 1*z j 2*z j 3)
    cost h k (x k 0) g (input 0) (input 1) (input 2) (input 3) =
      I + M/x k 0 - g*ClockReserve.fast h x z k := by
  intro input I T M
  unfold I M total ClockReserve.fast cost
  rw [sum_div,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [ClockMean.four (x j),ClockMean.four (z j)]
  dsimp only [inst,T,input]
  ring

end
end ClockFive

open ClockFive ClockExit Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

theorem condorcet_clock_five_reduction
    (tables : covers)
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
    (q : ℝ) (ql : 0 < q) (qu : q ≤ 1/5) (e : ClockEcho.elapsed q = 1-(1-h)^k)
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
  intro W B p F w y J K P Q E input T I M r
  have qt : q < 1 := by linarith
  have timeLo := large_time q ql qu
  rw [e] at timeLo
  rcases le_total w (6/25) with wh|wl
  · apply condorcet_clock_private_cutoff h pos small n k kn x z start bounds inactive nextTick wh
    change 29/10*w-1/500 ≤ 1-(1-h)^k
    linarith
  have kp : 0 < k := by
    by_contra! hk
    rw [show k = 0 by omega,pow_zero] at timeLo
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
  have rate (i) : x k i-z k i ≤ ClockEcho.cap (1-x k i) := by
    rw [← allowed_eq]
    exact (bds k le_rfl i).2.2.2.2
  have val (i) : ClockPrivate.valid h k (input i) :=
    ⟨start i,fun j hj => ⟨(bds j hj i).2.2.1,(bds j hj i).2.2.2.1,(bds j hj i).2.1⟩,
      fun j hj => inactive j (hj.trans_le kn) i,fun j hj => nextTick j (hj.trans_le kn) i⟩
  choose a law using fun i => condorcet_clock_retirement_distribution h pos h1 k (input i) (val i)
  let t (i) := means h k (a i)
  have ok (i) := condorcet_clock_retirement_five h pos h1 k kp (input i) (a i) (law i)
    q ql qt e (xl i) (rate i)
  have was (i) : X q (t i) = x k i := by
    have v : (t i) 1 = (1-x k i)/ClockEcho.elapsed q := (ok i).1
    rw [X,v,mul_div_cancel₀ _ (limits ql qt).2.1.ne',sub_sub_cancel]
  have off (i) : ClockFive.B q (t i) = z k i := by
    have v : (t i) 2 = (x k i-z k i)/(1-ClockEcho.elapsed q) := (ok i).2.1
    rw [ClockFive.B,was,v,mul_div_cancel₀ _ (sub_pos.mpr (limits ql qt).2.2.1).ne',sub_sub_cancel]
  have floor (i) : ClockMean.L ≤ x k i := by unfold ClockMean.L; linarith only [xl i]
  have bb (i) : band q (t i) := by rw [band,was]; exact ⟨floor i,xu i⟩
  have rep (i) : represented q (t i) :=
    ⟨wt q (t i 1) (t i 2) (t i 3) (t i 4),(ok i).2.2.2⟩
  have past : (x k 0-z k 0)/(1-ClockEcho.elapsed q) ≤ (1-x k 0)/ClockEcho.elapsed q := by
    have v := condorcet_clock_retirement_moments h pos h1 k kp (input 0) (a 0) (law 0)
    rw [e,sub_sub_cancel]
    change (x k 0-z k 0)/(1-h)^k ≤ (1-x k 0)/(1-(1-h)^k)
    have v1 : 0 ≤ mean k (a 0) (bendMass h k) := v.2.2.1
    have v2 : mean k (a 0) (bendMass h k) ≤ (1-x k 0)/(1-(1-h)^k)-(x k 0-z k 0)/(1-h)^k := v.2.2.2.1
    exact sub_nonneg.mp (v1.trans v2)
  obtain ⟨s⟩ := tables q (x k 0) w (x k 0-z k 0) br ql qu (xl 0) (xu 0) wl wh
    (sub_nonneg.mpr (bds k le_rfl 0).2.2.2.1) (ok 0).2.2.1 past
  have price : I+M/x k 0-s.γ*F ≤ s.G (t 1) (t 2) (t 3) := by
    have g := condorcet_clock_five_price h pos small k kp q w r br e (input 0) (input 1)
      (input 2) (input 3) (a 0) (a 1) (a 2) (a 3) (law 0) (law 1) (law 2) (law 3)
      (show 1/2 ≤ x k 0 by linarith only [xl 0]) s
    exact (cost_id h k x z s.γ).symm.le.trans g
  have fp := fee_bound (x k) (W-F) (lo 0 fun i => (bds k le_rfl i).2.2.1).2
  have cg : 0 ≤ credit w s.γ br := div_nonneg s.sign (ClockEcho.budget br wh).le
  have budgetOk := condorcet_clock_five_budget q (x k 0) w r (credit w s.γ br) (ClockEcho.delta br)
    s.G ql qt (floor 0) (xu 0) cg s.linear s.cycleG s.terminal (t 1) (t 2) (t 3)
    (bb 1) (bb 2) (bb 3) (rep 1) (rep 2) (rep 3)
  simp only [budget,was,off,charge] at budgetOk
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
