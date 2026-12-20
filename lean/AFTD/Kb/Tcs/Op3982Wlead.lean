import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982Wp
import AFTD.Kb.Tcs.Op3982WA
import AFTD.Kb.Tcs.Op3982WB
import AFTD.Kb.Tcs.Op3982Lead

/-!
# op_3982_wlead

Topic: combinatorics   Node: 5f7b07f256c5

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Score lead sequence of the witness: α = Bool, p = op_3982_wp, ℓ = 6, A = op_3982_wA = 001100, B = op_3982_wB = 100010.
-/

/-- The witness instance of the target's lead sequence, at ℓ = 6 with patterns 001100 and 100010. -/
noncomputable def op_3982_wlead (n : ℕ) : ℝ := op_3982_lead op_3982_wp op_3982_wA op_3982_wB n
