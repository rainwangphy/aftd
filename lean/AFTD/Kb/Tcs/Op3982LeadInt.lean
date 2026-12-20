import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982PackIter
import AFTD.Kb.Tcs.Op3982Rup
import AFTD.Kb.Tcs.Op3982PackSlot

/-!
# op_3982_leadInt

Topic: combinatorics   Node: 18542ab3fd88

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The fully computable integer lead: 2*U + Z − 76^n, where Z is the packed field for score difference 0 and U is the packed field holding the total weight of all strictly positive score differences, both read off from op_3982_packIter (n − 5) after multiplying the total by the packed repunit op_3982_rup 241 with zero-offset 120 (so field 361 holds the sum over offsets 121..361, i.e. over all positive d ≤ 241).
-/

/-- Computable packed integer lead: 2*(sum of positive-score weights) + (zero-score weight) − 76^n. -/
def op_3982_leadInt (n : ℕ) : ℤ := let tot : ℕ := (op_3982_packIter (n - 5)).sum
  let up : ℕ := op_3982_packSlot 361 (tot * op_3982_rup 241)
  let mid : ℕ := op_3982_packSlot 120 tot
  ((2 * up + mid : ℕ) : ℤ) - ((76 ^ n : ℕ) : ℤ)
