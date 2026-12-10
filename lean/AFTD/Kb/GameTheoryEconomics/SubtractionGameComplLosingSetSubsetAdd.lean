import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl

/-!
# subtraction_game_compl_losing_set_subset_add

Topic: combinatorial_games   Node: 73e58dfe4ca9

Provenance: helper lemma. arXiv:2612.10523, Lemma 2.1

In any normal-play subtraction game on h heaps with move set S avoiding zero, the complement of the set of losing positions is contained in the pointwise sum of the losing set and S.
-/

open scoped Pointwise in
/-- The complement of the losing positions is contained in their sum with the move set. -/
theorem subtraction_game_compl_losing_set_subset_add {h : ℕ}
    (S : Set (Fin h → ℕ)) (hS : ∀ s ∈ S, s ≠ 0) :
    (P_positions S)ᶜ ⊆ P_positions S + S := ((subtraction_P_positions_eq_iff_compl S hS _).mp rfl).subset
