import AFTD.Prelude

/-!
# op_3982_packSlot

Topic: combinatorics   Node: eb3f74052970

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

The k-th packed field of the natural number x: (x >>> (900*k)) mod 2^900.
-/

/-- Extract the score field at offset k from a packed natural. -/
def op_3982_packSlot (k x : ℕ) : ℕ := (x >>> (900 * k)) % (1 <<< 900)
