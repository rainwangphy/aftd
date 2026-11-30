import AFTD.Prelude

/-!
# suffix_indicators

Topic: learning   Node: 4bc91a93db72

Provenance: helper lemma. step towards prop6_switch_seq_one

The family of n suffix indicators on Fin n: the functions j ↦ (i ↦ decide (j.val ≤ i.val)) for j : Fin n. Note this family omits the all-false function (covered by prefix_indicators).
-/

def suffix_indicators (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.image (fun j : Fin n => (fun i : Fin n => decide (j.val ≤ i.val) : Fin n → Bool))
