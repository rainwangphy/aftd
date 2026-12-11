import AFTD.Prelude

/-!
# winkler_displacement

Topic: combinatorics   Node: 49b2350b585e

Provenance: helper lemma. step towards winkler_twenty_four_eq_bound

The total displacement potential of a 24-bin configuration: the sum over all bins i of the sum, over the two cards sitting in bin i, of the distance |card label − i|. Both cards are counted separately, so a full bin contributes its multiplicity.
-/

/-- Total multiplicity-counted distance between cards and their home bins, as an integer potential. -/
def winkler_displacement (c : Fin 24 → Sym2 (Fin 24)) : ℤ := ∑ i : Fin 24, Sym2.lift ⟨fun a b : Fin 24 => |(a : ℤ) - (i : ℤ)| + |(b : ℤ) - (i : ℤ)|, by
    intro a b; dsimp only; rw [add_comm]⟩ (c i)
