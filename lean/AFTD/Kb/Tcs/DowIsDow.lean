import AFTD.Prelude

/-!
# dow_is_dow

Topic: combinatorics   Node: 2ace9578e4a2

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

A finite word w is a double occurrence word (DOW) if every symbol that occurs in w occurs exactly twice in w.
-/

/-- A double occurrence word (DOW) is a word where every symbol appearing in it occurs exactly twice. -/
def dow_is_dow {α : Type*} [DecidableEq α] (w : List α) : Prop := ∀ x ∈ w, w.count x = 2
