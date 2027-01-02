import AFTD.Prelude

/-!
# pattern_satisfies

Topic: combinatorics   Node: 8c00f6ad965c

Provenance: formalization of a published result. Source: arXiv:2612.45248, Section 6.2

A Boolean assignment x : Fin n → Bool satisfies a pattern p : Fin n → Option Bool if for every coordinate i : Fin n and every Boolean value b : Bool, p i = some b implies x i = b.
-/

/-- A Boolean assignment satisfies a pattern if it agrees with the pattern on all specified coordinates. -/
def pattern_satisfies {n : ℕ} (p : Fin n → Option Bool) (x : Fin n → Bool) : Prop := ∀ i : Fin n, ∀ b : Bool, p i = some b → x i = b
