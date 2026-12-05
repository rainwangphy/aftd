import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# is_language_decomposition

Topic: automata   Node: e9bbb3fac957

Provenance: formalization of a published result. Source: arXiv:2612.05989 Definition 1

A finite set S of regular languages is a decomposition of a language L if S is nonempty, every language L' in S is regular with myhill_nerode_index L' < myhill_nerode_index L, and a word x belongs to L if and only if x belongs to every language L' in S.
-/

/-- A decomposition of L into strictly simpler regular languages whose intersection is L. -/
def is_language_decomposition {α : Type*} (L : Language α) (S : Finset (Language α)) : Prop := S.Nonempty ∧ (∀ L' ∈ S, L'.IsRegular ∧ myhill_nerode_index L' < myhill_nerode_index L) ∧ (∀ x : List α, x ∈ L ↔ ∀ L' ∈ S, x ∈ L')
