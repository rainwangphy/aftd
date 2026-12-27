import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementBook
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCutoff
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateTail
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCharge
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetainedParameters
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementQuote
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTransfer
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMixedEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSignalPrefix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementTensor

/-!
# condorcet_clock_private_certificate

Topic: social_choice   Node: b26e52c1df76

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, existing retirement argument for condorcet_clock_private_drift in CD2737BTransfer.lean. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_tail.md. This is conditional on the stated hypotheses and supplies no coverage data.

If every remaining observation outside the cutoff and small-readiness regimes admits the stated moment certificate, then the private drift inequality holds for every admissible clock history.
-/

namespace ClockOffer
open ClockExit ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000

def prod3 (x : Vec) : ℝ := x 1*x 2*x 3
def ready (x b : Vec) := prod3 x-prod3 b+(x 0-b 0)/x 0

def easy (Z w S : ℝ) (x b : Vec) :=
  (w ≤ 6/25 ∧ 29/10*w-1/500 ≤ Z) ∨
  ready x b ≤ 1/200000 ∨ (w ≤ 6/25 ∧ ready x b ≤ 1/5) ∨
  (6/25 ≤ w ∧ 5/3*ready x b ≤ S-x 0*(58/100)^3+14/1000000)

def support (w : ℝ) (x b : Vec) :=
  let T := joint (x 1) (x 2) (x 3) (b 1) (b 2) (b 3)
  ((x 0-b 0)/x 0)*(28/25*(4/5*(T-prod3 b)-4/25*(prod3 x-prod3 b))-
    (4/5+13/10*w)*prod3 b)

def mult (w γ : ℝ) := K w*cap w+J w*w*(1-γ)

def certified (Z w S : ℝ) (i : Bool) (x b : Vec) : Prop :=
  ∀ a c d : Vec, moment Z (x 1) (b 1) a → moment Z (x 2) (b 2) c →
    moment Z (x 3) (b 3) d →
    ∃ p : Book Z (x 0), ClockOffer.nonneg p.rows a c d ∧ 0 ≤ mult w p.rate ∧
      0 ≤ mult w p.rate*(S-delta i)/(ClockQuad.β-cut i-w) -
        K w*(prod3 x-prod3 b)+support w x b-J w*tensor (p.rows 0) a c d

end
end ClockOffer

open ClockOffer ClockExit Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 25000

theorem condorcet_clock_private_certificate
    (coverage : ∀ (Z w S : ℝ) (br : Bool) (x b : Vec),
      window Z w S br x b → ¬ easy Z w S x b → certified Z w S br x b)
    (h : ℝ) (pos : 0 < h) (small : 1000000000000*h ≤ 1) (n k : ℕ) (kn : k ≤ n)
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
  let Z := 1-(1-h)^k
  have early := condorcet_clock_private_cutoff h pos small n k kn x z start bounds inactive nextTick
  by_cases solved : easy Z w (W-F) (x k) (z k)
  · rcases solved with e|e
    · exact early e.1 e.2
    · exact condorcet_clock_private_tail h pos small n k kn x z start bounds inactive nextTick e
  have kp : 0 < k := by
    by_contra! u
    have k0 : k = 0 := by omega
    have w0 : w = 0 := by simp [w,F,ClockReserve.fast,k0]
    have z0 : Z = 0 := by simp [Z,k0]
    exact solved (Or.inl ⟨by rw [w0]; norm_num,by rw [w0,z0]; norm_num⟩)
  obtain ⟨pp,i,sat,win⟩ := condorcet_clock_retirement_window h pos small n k kn kp
    x z start bounds inactive nextTick
  change 0 < p at pp
  change p*(W-ClockEcho.delta i) = ClockQuad.β-ClockEcho.cut i at sat
  change window Z w (W-F) i (x k) (z k) at win
  have bds (j) (hj : j ≤ k) := bounds j (hj.trans kn)
  have nx (j) (hj : j < k) := nextTick j (hj.trans_le kn)
  have val (u) : ClockPrivate.valid h k (input u) :=
    ⟨start u,fun j hj => ⟨(bds j hj u).2.2.1,(bds j hj u).2.2.2.1,(bds j hj u).2.1⟩,
      fun j hj => inactive j (hj.trans_le kn) u,fun j hj => nx j hj u⟩
  have low : 58/100 ≤ x k 0 := by
    have a := (bds k le_rfl 0).1
    unfold ClockReserve.cap at a
    linarith only [a]
  have rstep := bound_rate pos (fun j (hj : j < k) i => (bds j hj.le i).2.2.2.2) nx 0
  obtain ⟨u,v,t,mu,mv,mt,costs⟩ := condorcet_clock_retirement_book h pos small k kp _ _ _ _
    (val 0) (val 1) (val 2) (val 3) low (fun j hj => (bds j hj 0).2.1) rstep
  obtain ⟨bill,nn,mp,upper⟩ := coverage Z w (W-F) i (x k) (z k) win solved u v t mu mv mt
  have pay := costs bill nn
  have eq : cost h k (x k 0) bill.rate (input 0) (input 1) (input 2) (input 3) =
      I+M/x k 0-bill.rate*F := ClockTail.cost_id h k x z bill.rate
  rw [eq] at pay
  have wl := win.2.2.1
  have wh := win.2.2.2.1
  have jp := (ClockEcho.gains w wl wh).1
  have calc1 := condorcet_clock_private_charge W F (I+M/x k 0) p w bill.rate E
    (ClockOffer.support w (x k) (z k)) (W-F) i pp wh rfl sat le_rfl mp
  have total : 0 ≤ ClockEcho.K w*(ClockEcho.cap w/p-E) +
      ClockEcho.J w*(F-(I+M/x k 0)) + ClockOffer.support w (x k) (z k) := by
    apply le_trans _ calc1
    apply le_trans upper
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left pay jp) _
  have te : T k = ClockEcho.joint (x k 1) (x k 2) (x k 3) (z k 1) (z k 2) (z k 3) :=
    ClockEcho.trigger_repr x z k
  have jk : J = ClockEcho.J w ∧ K = ClockEcho.K w := by
    unfold J K y
    rw [ClockOffer.speed]
    exact ⟨rfl,rfl⟩
  rw [jk.1,jk.2,ClockOffer.speed,te,sub_sub]
  exact total
