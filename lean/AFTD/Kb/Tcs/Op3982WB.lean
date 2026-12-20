import AFTD.Prelude

/-!
# op_3982_wB

Topic: combinatorics   Node: 5b288f7cae6d

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Witness pattern B = 100010 of length 6 over Bool.
-/

/-- Witness pattern B = 100010 (positions 0 and 4 are true). -/
def op_3982_wB : Fin 6 → Bool := ![true, false, false, false, true, false]
