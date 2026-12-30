import AFTD.Prelude

/-!
# list_is_pos_nonincreasing

Topic: integer_programming   Node: fc1c20d5d16b

Provenance: formalization of a published result. Source: arXiv:2612.44057 Sec. 1-2

A list of rational numbers is positive nonincreasing if each entry is strictly positive and the sequence is nonincreasing.
-/

/-- Predicate that a list of rational numbers has strictly positive and nonincreasing entries. -/
def list_is_pos_nonincreasing (l : List ℚ) : Prop := (∀ x ∈ l, 0 < x) ∧ l.SortedGE
