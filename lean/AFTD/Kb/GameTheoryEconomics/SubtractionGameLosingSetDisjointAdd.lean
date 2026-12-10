import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.PPositions

/-!
# subtraction_game_losing_set_disjoint_add

Topic: combinatorial_games   Node: 3506508f6f3d

Provenance: helper lemma. arXiv:2612.10523, Lemma 2.1

In any normal-play subtraction game on h heaps with move set S avoiding zero, the set of losing positions (P-positions) is disjoint from its pointwise sum with S.
-/

open scoped Pointwise in
/-- The losing positions in a subtraction game are disjoint from their sum with the move set. -/
theorem subtraction_game_losing_set_disjoint_add {h : ℕ}
    (S : Set (Fin h → ℕ)) (hS : ∀ s ∈ S, s ≠ 0) :
    Disjoint (P_positions S) (P_positions S + S) := by
  have h := (subtraction_P_positions_eq_iff_compl S hS (P_positions S)).mp rfl
  rw [← h]
  exact disjoint_compl_right
