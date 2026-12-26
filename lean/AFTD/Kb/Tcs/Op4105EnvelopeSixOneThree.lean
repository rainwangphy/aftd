import AFTD.Prelude
import AFTD.Kb.Tcs.ErdosFranklHmEnvelope

/-!
# op_4105_envelope_six_one_three

Topic: combinatorics   Node: 19adbd8f8d5c

Provenance: helper lemma. folklore

For r = 3, t = 1, and n = 6 (with d = 5, so r ∤ d), the Hilton-Milner envelope equals 18.
-/

/-- At parameters r = 3, t = 1, n = 6 (with d = 5, so 3 ∤ 5), the Hilton-Milner envelope equals 18. -/
theorem op_4105_envelope_six_one_three :
    erdos_frankl_hm_envelope 6 1 3 = 18 := rfl
