import AFTD.Prelude
import AFTD.Kb.Tcs.ListSwitches

/-!
# list_switches_nil

Topic: learning   Node: 6337af45247f

Provenance: helper lemma. arXiv:2611.28727 Fig. 9

The number of switches in the empty list of booleans is zero.
-/

/-- The empty list has zero switches. -/
theorem list_switches_nil : list_switches [] = 0 := rfl
