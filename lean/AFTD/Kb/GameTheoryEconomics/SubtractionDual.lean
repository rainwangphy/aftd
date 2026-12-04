import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositions

/-!
# subtraction_dual

Topic: combinatorial_games   Node: f0dc07904917

Provenance: formalization of a published result. Source: arXiv:2612.03458 Definition 3.1

For any natural number n and subtraction set S : Set (Fin n → ℕ), the dual subtraction set subtraction_dual S is the set of all non-zero P-positions of S, namely (subtraction_p_positions S : Set (Fin n → ℕ)) \ {0}.
-/

/-- The dual subtraction set S*, defined as the set of non-zero P-positions of S on Fin n → ℕ. -/
def subtraction_dual {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) := (subtraction_p_positions S : Set (Fin n → ℕ)) \ {0}
