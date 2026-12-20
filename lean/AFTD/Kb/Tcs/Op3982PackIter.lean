import AFTD.Prelude
import AFTD.Kb.Tcs.Op3982PackStep
import AFTD.Kb.Tcs.Op3982PackInit

/-!
# op_3982_packIter

Topic: combinatorics   Node: 4ad3e6f157a6

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The packed state after k transfer steps: op_3982_packStep iterated k times on op_3982_packInit.
-/

/-- k-fold iterate of the packed transfer step. -/
def op_3982_packIter (k : ℕ) : List ℕ := Nat.iterate op_3982_packStep k op_3982_packInit
