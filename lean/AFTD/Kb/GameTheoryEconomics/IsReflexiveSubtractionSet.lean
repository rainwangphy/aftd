import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDual

/-!
# is_reflexive_subtraction_set

Topic: combinatorial_games   Node: a6032bb6f812

Provenance: formalization of a published result. Source: arXiv:2612.03458 Definition 3.1

For any natural number n, a subtraction set S : Set (Fin n → ℕ) is reflexive if the dual of its dual equals S, that is, subtraction_dual (subtraction_dual S) = S.
-/

/-- A subtraction set S on Fin n → ℕ is reflexive if its double dual (S*)* equals S. -/
def is_reflexive_subtraction_set {n : ℕ} (S : Set (Fin n → ℕ)) : Prop := subtraction_dual (subtraction_dual S) = S
