import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerForwardSlot

/-!
# cycle_power_forward_slots

Topic: combinatorics   Node: e3010c2debf6

Provenance: formalization of a published result. Source: arXiv:2611.34620, Section 3

For natural numbers n and r and a finite subset I of ZMod n, cycle_power_forward_slots n r I is the finite subset of ZMod n formed by the union over all x in I of the forward slots cycle_power_forward_slot n r x.
-/

/-- Union of forward slots Q_r(I) for a finite subset I of ZMod n in the r-th cycle power. -/
def cycle_power_forward_slots (n r : ℕ) (I : Finset (ZMod n)) : Finset (ZMod n) := I.biUnion (cycle_power_forward_slot n r)
