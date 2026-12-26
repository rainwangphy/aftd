import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockQuinticFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockTangentVertices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementChords
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementFive
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor

/-!
# condorcet_clock_tangent_chord

Topic: social_choice   Node: a28e1f70875f

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

For q in [1/5,1), the quintic bound on survival and the speed cap imply a linear upper bound on the live moment V in terms of the first moment A, and the upper bound F on A.
-/

namespace ClockTangent
open ClockGuard ClockEcho ClockFive ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 5000000

def frontier (q : ℝ) := dg q*(1+q*ClockGuard.g q)
def tilt (q : ℝ) := elapsed q*(269/500+461/1000*(q+ClockGuard.lift q)) /
    (21/50*(1-elapsed q))

lemma tilt_nonneg {q : ℝ} (l : 1/5 ≤ q) (u : q < 1) : 0 ≤ tilt q := by
  have ql : 0 < q := by linarith
  obtain ⟨_,p,h,_⟩ := ClockFive.limits ql u
  have t := (ClockGuard.zone ql.le u.le).2.2.1
  have z := sub_pos.mpr h
  unfold tilt
  positivity

lemma frontier_eq {q : ℝ} (l : 1/5 ≤ q) (u : q < 1) :
    1-elapsed q*frontier q = ClockGuard.bound q := by
  obtain ⟨_,_,_,_,e,_⟩ := ClockFive.limits (show 0 < q by linarith) u
  unfold frontier ClockGuard.bound ClockGuard.lift
  rw [← mul_assoc,e]
  ring
end
end ClockTangent

open ClockTangent ClockEcho ClockFive
set_option maxHeartbeats 5500000

theorem condorcet_clock_tangent_chord (q A V : ℝ) (l : 1/5 ≤ q) (u : q < 1)
    (old : V ≤ A) (low : ClockGuard.bound q ≤ 1-elapsed q*A)
    (speed : (1-elapsed q)*V ≤ ClockEcho.cap (elapsed q*A)) :
    A ≤ frontier q ∧ V ≤ line (dg q) (tilt q) A := by
  have ql : 0 < q := by linarith
  obtain ⟨_,p,h,_,e,f⟩ := ClockFive.limits ql u
  have z := sub_pos.mpr h
  constructor
  · rw [← frontier_eq l u] at low
    exact le_of_mul_le_mul_left (by linarith : elapsed q*A ≤ elapsed q*frontier q) p
  rcases le_total A (dg q) with r|r
  · unfold line
    linarith only [old,r,mul_nonneg (tilt_nonneg l u) (sub_nonneg.mpr r)]
  have a : 1-elapsed q*A ≤ 29/50+21/50*q := by
    linarith only [e,mul_le_mul_of_nonneg_left r p.le]
  have chord : ClockEcho.cap (elapsed q*A) ≤ bar q +
      ((1-elapsed q*A)-(29/50+21/50*q))*(269/500+461/1000*(q+ClockGuard.lift q))/(21/50) := by
    unfold ClockGuard.bound at low
    unfold ClockEcho.cap ClockQuad.H bar
    linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr low)]
  have t : (1-elapsed q)*tilt q =
      elapsed q*(269/500+461/1000*(q+ClockGuard.lift q))/(21/50) := by
    unfold tilt
    field_simp
  apply le_of_mul_le_mul_left _ z
  rw [line,mul_sub,f,← mul_assoc,t]
  linarith only [speed,chord,congrArg (fun x => x*(269/500+461/1000*(q+ClockGuard.lift q))) e]
