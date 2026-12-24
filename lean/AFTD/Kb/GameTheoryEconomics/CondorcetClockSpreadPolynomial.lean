import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_spread_polynomial

Topic: social_choice   Node: 9fdb08682d70

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77453–57, 77469 and 77473. See state/campaigns/condorcet_four_tools/clock_joint.md. Strengthens the suffix payment at the asymmetric observations that arise with a single shared clock.

In the five homogeneous gaps of four sorted normalized survivals, the mixed drift pays both the marginal change of the variance and the change of its coefficient. The inequality holds also on the boundary of the nonnegative cone.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

set_option maxHeartbeats 42000000
set_option maxRecDepth 28000

theorem condorcet_clock_spread_polynomial (u v w r s : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    let t := u+v+w+r+s
    let a := ClockMean.L*t+ClockQuad.H*u
    let b := ClockMean.L*t+ClockQuad.H*(u+v)
    let c := ClockMean.L*t+ClockQuad.H*(u+v+w)
    let d := ClockMean.L*t+ClockQuad.H*(u+v+w+r)
    let m := (a+b+c+d)/4
    let z := ((a-m)^2+(b-m)^2+(c-m)^2+(d-m)^2)/10
    let g := ((a-m)*ClockMean.V a t+(b-m)*ClockMean.V b t+
      (c-m)*ClockMean.V c t+(d-m)*ClockMean.V d t)/5
    0 ≤ ClockMean.mix a b c d t - t^4*((t+3*(m-ClockMean.L*t))*g+
      3*((ClockMean.V a t+ClockMean.V b t+ClockMean.V c t+ClockMean.V d t)/4)*z) := by
  dsimp only [ClockMean.mix,ClockMean.Q,ClockMean.C,ClockMean.V,ClockQuad.H,ClockMean.L,ClockQuad.shape]
  ring_nf
  positivity
