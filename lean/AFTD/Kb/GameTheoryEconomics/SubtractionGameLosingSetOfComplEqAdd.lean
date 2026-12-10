import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PPositions
import AFTD.Kb.GameTheoryEconomics.SubtractionPPositionsEqIffCompl

/-!
# subtraction_game_losing_set_of_compl_eq_add

Topic: combinatorial_games   Node: 17f6c0948795

Provenance: helper lemma. arXiv:2612.10523, Lemma 2.1

In a normal-play subtraction game on h heaps with move set S avoiding zero, if a set of positions A satisfies Aᶜ = A + S, then A equals the set of all losing positions (P-positions).
-/

open scoped Pointwise in
/-- If the complement of A equals A + S, then A is the set of losing positions. -/
theorem subtraction_game_losing_set_of_compl_eq_add {h : ℕ}
    (S : Set (Fin h → ℕ)) (hS : ∀ s ∈ S, s ≠ 0)
    (A : Set (Fin h → ℕ)) (h : Aᶜ = A + S) :
    A = P_positions S := ((subtraction_P_positions_eq_iff_compl S hS A).mpr h).symm
