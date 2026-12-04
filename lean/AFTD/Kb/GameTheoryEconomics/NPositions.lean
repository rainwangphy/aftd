import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# N_positions

Topic: combinatorial_games   Node: 0caac2b5bb1e

Provenance: formalization of a published result. Source: arXiv:2612.03458 Section 1

For any dimension n and subtraction set S ⊆ (Fin n → ℕ), N_positions S is defined as the complement of P_positions S.
-/

/-- The set of N-positions (winning positions for the next player) in the subtraction game with moves S. -/
def N_positions {n : ℕ} (S : Set (Fin n → ℕ)) : Set (Fin n → ℕ) := (P_positions S)ᶜ
