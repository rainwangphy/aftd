import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameLoss
import AFTD.Kb.GameTheoryEconomics.DoublingGameMove
import AFTD.Kb.GameTheoryEconomics.DoublingGameOutcome
import AFTD.Kb.GameTheoryEconomics.DoublingStep

/-!
# doubling_game_equal_dist_loss

Topic: combinatorial_games   Node: d6d3ea9492e7

Provenance: formalization of a published result. Source: arXiv:2612.34504 Sec. 3

The equal distribution on k fields with n tokens each has no valid doubling moves, so it is a losing position (P-position) for the player whose turn it is.
-/

/-- The equal distribution has no moves and is a losing position. -/
theorem doubling_game_equal_dist_loss (k n : ℕ) :
    DoublingGameLoss (fun (_ : Fin k) => n) := by
  dsimp [DoublingGameLoss]
  apply DoublingGameOutcome.loss
  intro d' hmove
  rcases hmove with ⟨i, j, _, hlt, _⟩
  dsimp at hlt
  exact False.elim (lt_irrefl n hlt)
