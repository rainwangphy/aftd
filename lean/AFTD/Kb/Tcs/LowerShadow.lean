import AFTD.Prelude

/-!
# lower_shadow

Topic: combinatorics   Node: f400136960c8

Provenance: formalization of a published result. Source: arXiv:2612.34910, Section 1

For a family G of subsets of a finite type α and a natural number j, the lower shadow at level j of G is the family of all j-element subsets of α contained in at least one member of G.
-/

/-- The lower shadow (or j-shadow) at level j of a set family G. -/
def lower_shadow {α : Type*} [DecidableEq α] [Fintype α] (j : ℕ) (G : Finset (Finset α)) : Finset (Finset α) := (Finset.univ : Finset (Finset α)).filter (fun S => S.card = j ∧ ∃ A ∈ G, S ⊆ A)
