import AFTD.Prelude
import AFTD.Kb.Tcs.ErdosFranklHmEnvelope

/-!
# op_4105_smallest_envelope_value

Topic: combinatorics   Node: 4b77e1d6fca5

Provenance: helper lemma. folklore

For r = 3, t = 1, and n = 5 (with d = 4, so r ∤ d), the Hilton-Milner envelope equals 9.
-/

/-- At parameters r = 3, t = 1, n = 5 (with d = 4, so 3 ∤ 4), the Hilton-Milner envelope equals 9. -/
theorem op_4105_smallest_envelope_value :
    erdos_frankl_hm_envelope 5 1 3 = 9 := rfl
