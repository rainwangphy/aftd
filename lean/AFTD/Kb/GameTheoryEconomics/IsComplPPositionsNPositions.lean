import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NPositions
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# isCompl_P_positions_N_positions

Topic: combinatorial_games   Node: f43471008082

Provenance: helper lemma. arXiv:2612.03458 Section 2

For any dimension n and subtraction set S ⊆ (Fin n → ℕ), P_positions S and N_positions S are complementary sets, that is, IsCompl (P_positions S) (N_positions S).
-/

/-- P-positions and N-positions form a complementary partition of the position space. -/
theorem isCompl_P_positions_N_positions {n : ℕ} (S : Set (Fin n → ℕ)) :
    IsCompl (P_positions S) (N_positions S) := by
  simpa [N_positions] using isCompl_compl (x := P_positions S)
