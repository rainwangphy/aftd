import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NimPileGame
import AFTD.Kb.GameTheoryEconomics.MooresNim
import AFTD.Kb.GameTheoryEconomics.MooresNimMoves
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# nim_pile_game_at_most_eq

Topic: combinatorial_games   Node: cc29ffcd3afb

Provenance: helper lemma. arXiv:2612.25516 Table 1 and Section 4, step for Corollary 7.1

The ordinary at-most rule of the four-family game agrees with the independent at-most game on n piles with bound k.
-/

theorem nim_pile_game_at_most_eq (n k : ℕ) :
    nim_pile_game n k false false = MooresNim n k := by
  have ext_moves (G H : ImpartialGame (Fin n → ℕ)) (h : G.moves = H.moves) : G = H := by
    cases G
    cases H
    simp only at h
    cases h
    rfl
  apply ext_moves
  funext x y
  apply propext
  simp [nim_pile_game, MooresNim, moores_nim_moves, Nat.succ_le_iff]
