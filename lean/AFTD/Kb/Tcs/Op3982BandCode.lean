import AFTD.Prelude

/-!
# op_3982_bandCode

Topic: combinatorics   Node: 8580278673a8

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Code a suffix of at most five letters over Bool as an element of Fin 32, with the i-th letter contributing 2^i.
-/

/-- Binary code (little-endian) of a 5-letter Bool suffix as an element of Fin 32. -/
def op_3982_bandCode (g : Fin 5 → Bool) : Fin 32 := ⟨∑ i : Fin 5, if g i then 2 ^ i.val else 0, by revert g; decide⟩
