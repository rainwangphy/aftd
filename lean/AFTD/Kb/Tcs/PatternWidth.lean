import AFTD.Prelude

/-!
# pattern_width

Topic: combinatorics   Node: 22e8d6a7ad7b

Provenance: formalization of a published result. Source: arXiv:2612.45248, Section 6.2

The width of a pattern p : Fin n → Option Bool on n Boolean variables is the number of coordinate positions where p is not none (i.e. isSome is true).
-/

/-- The width of a pattern on n Boolean variables is the number of coordinates it fixes. -/
def pattern_width {n : ℕ} (p : Fin n → Option Bool) : ℕ := (Finset.univ.filter (fun i => (p i).isSome)).card
