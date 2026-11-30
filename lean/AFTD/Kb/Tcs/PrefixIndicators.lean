import AFTD.Prelude

/-!
# prefix_indicators

Topic: learning   Node: 6ce4992b35e2

Provenance: helper lemma. step towards prop6_switch_seq_one

The family of n prefix indicators on Fin n: the functions j ↦ (i ↦ decide (i.val < j.val)) for j : Fin n. Note this family omits the all-true function (covered by suffix_indicators).
-/

def prefix_indicators (n : ℕ) : Finset (Fin n → Bool) := Finset.univ.image (fun j : Fin n => (fun i : Fin n => decide (i.val < j.val) : Fin n → Bool))
