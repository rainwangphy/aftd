import AFTD.Prelude

/-!
# odd_strings

Topic: quantum   Node: 75beda1aef88

Provenance: formalization of a published result. Source: arXiv:2612.01489, Sec. 2

For a natural number n, odd_strings n is the Finset of all functions s : Fin n → ZMod 2 such that ∑ i : Fin n, s i = 1 in ZMod 2.
-/

/-- The finset of functions s : Fin n -> ZMod 2 whose sum is 1 in ZMod 2. -/
def odd_strings (n : ℕ) : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun s => ∑ i, s i = 1)
