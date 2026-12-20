import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982PackWt

/-!
# op_3982_packInit

Topic: combinatorics   Node: 10e7c4aae13e

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Initial packed state: 32 natural numbers, one per 5-letter state s, equal to op_3982_packWt s shifted left by 900 * 120 bits so that entry k of the packed number is a field of 900 bits at offset k * 900, with offset index k = 120 corresponding to score difference 0.
-/

/-- Packed initial state: 32 big naturals, field k at bit offset 900*k, zero-offset at k = 120. -/
def op_3982_packInit : List ℕ := (List.finRange 32).map (fun i => op_3982_packWt i.val <<< (900 * 120))
