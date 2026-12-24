import AFTD.Prelude

/-!
# condorcet_rank_pulse_release_obstruction

Topic: social_choice   Node: d7b45222e600

Provenance: helper lemma. OP-4157, IN-2704. Independent tests of competing clocks on shared diagrams. See state/campaigns/condorcet_four_tools/pulse.md and experiment 76993.

For the explicit two-tick expressions PulseTest.twoShared and PulseTest.independent, evaluated at ring probability 1/25, the first plus .0011 is strictly smaller than the second. These expressions model the next pulse probability on four replies to two shared and two independent inputs versus four replies to four independent inputs.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace PulseTest

def nextMass (a u : ℚ) : ℚ := a ^ 4 - (a-u) ^ 4

def independent (h : ℚ) : ℚ :=
  let a := 1-h
  let u := a^4
  let c := a-h*u
  let v := c^4
  nextMass (a-h*nextMass a u) (nextMass c v)

def twoShared (h : ℚ) : ℚ :=
  let a := 1-h
  let u := a^4
  let b := a-u
  let c := a-h*u
  let v := c^4
  let t := a*u-v
  let w := c^2-(c-v)^2
  let p : ℚ → ℚ := fun k => 1-h/2-2*h*u*(b/(k+1)+u/(k+2))
  b^2*nextMass (p 0) w +
    2*b*(t*nextMass (p 1) w + v*nextMass (p 1) (c^2)) +
    t^2*nextMass (p 2) w + ((a*u)^2-t^2)*nextMass (p 2) (c^2)

end PulseTest

theorem condorcet_rank_pulse_release_obstruction :
    PulseTest.twoShared (1/25) + 11/10000 < PulseTest.independent (1/25) := by
  decide +kernel
