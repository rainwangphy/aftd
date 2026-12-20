import AFTD.Prelude

/-!
# op_3982_wA

Topic: combinatorics   Node: f27d990ec023

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Witness pattern A = 001100 of length 6 over Bool.
-/

/-- Witness pattern A = 001100 (positions 2 and 3 are true). -/
def op_3982_wA : Fin 6 → Bool := ![false, false, true, true, false, false]
