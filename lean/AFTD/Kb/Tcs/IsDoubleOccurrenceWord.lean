import AFTD.Prelude

/-!
# is_double_occurrence_word

Topic: graphs   Node: 8a70d26f499a

Provenance: formalization of a published result. Source: arXiv:2612.07362, Excluded Minors for Pseudo-Orientable Ribbon Graphs, Section 1

A word w : Fin (2 * n) -> Fin n is a double-occurrence word if every symbol e : Fin n has exactly two occurrences in w.
-/

/-- A word on n symbols of length 2n is a double-occurrence word if each symbol occurs exactly twice. -/
def is_double_occurrence_word {n : ℕ} (w : Fin (2 * n) → Fin n) : Prop := ∀ e : Fin n, (Finset.univ.filter (fun k => w k = e)).card = 2
