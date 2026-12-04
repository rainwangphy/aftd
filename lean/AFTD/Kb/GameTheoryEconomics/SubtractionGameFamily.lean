import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_game_family

Topic: combinatorial_games   Node: 7346cbf733c5

Provenance: formalization of a published result. Source: arXiv:2612.03786, Section 1, line 145

For any dimension n and any set of positions W ⊆ Fin n → ℕ, subtraction_game_family W is the family of all subtraction sets S ⊆ (Fin n → ℕ) avoiding 0 such that the set of P-positions of S is W.
-/

/-- The family of all subtraction sets S ⊆ (Fin n → ℕ) avoiding 0 whose P-position set is W. -/
def subtraction_game_family {n : ℕ} (W : Set (Fin n → ℕ)) : Set (Set (Fin n → ℕ)) := {S | (∀ s ∈ S, s ≠ 0) ∧ P_positions S = W}
