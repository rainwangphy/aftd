import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NPositions
import AFTD.Kb.GameTheoryEconomics.ZeroMemPPositions
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# zero_not_mem_N_positions

Topic: combinatorial_games   Node: 7399dca90137

Provenance: helper lemma. arXiv:2612.03458 Section 1

For any dimension n and subtraction set S ⊆ (Fin n → ℕ), the zero position 0 does not belong to N_positions S.
-/

/-- The zero position is never an N-position in any subtraction game. -/
theorem zero_not_mem_N_positions {n : ℕ} (S : Set (Fin n → ℕ)) :
    (0 : Fin n → ℕ) ∉ N_positions S := by
  simp [N_positions, zero_mem_P_positions]
