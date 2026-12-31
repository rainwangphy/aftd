import AFTD.Prelude

/-!
# is_placement_of

Topic: approximation   Node: 8c07965d3c95

Provenance: formalization of a published result. Source: arXiv:2612.46250 Section 2.1

A function pos places each input string in S in a word w if each string u in S occurs in w starting at position pos u.
-/

/-- A placement family pos places each input string u in S at position pos u in the ambient string w. -/
def is_placement_of {α : Type*} [DecidableEq α]
    (w : List α) (S : Finset (List α)) (pos : List α → ℕ) : Prop := ∀ u ∈ S, (w.drop (pos u)).take u.length = u
