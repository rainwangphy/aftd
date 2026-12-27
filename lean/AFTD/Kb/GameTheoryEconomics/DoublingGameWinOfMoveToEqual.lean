import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameMove
import AFTD.Kb.GameTheoryEconomics.DoublingGameWin
import AFTD.Kb.GameTheoryEconomics.DoublingGameEqualDistLoss
import AFTD.Kb.GameTheoryEconomics.DoublingGameOutcome

/-!
# doubling_game_win_of_move_to_equal

Topic: combinatorial_games   Node: 84e81011e234

Provenance: original. Related work: arXiv:2612.34504 Sec. 6, question 3 -- Fair balancing of numbers under the doubling rule

In the two-player doubling equalization game on k fields, any token distribution d from which a valid doubling move directly reaches the equal distribution (n, ..., n) is a winning position for the player whose turn it is.
-/

/-- Any distribution that can reach the equal distribution in one doubling move is a winning position. -/
theorem doubling_game_win_of_move_to_equal (k n : ℕ) (d : Fin k → ℕ)
    (hm : doubling_game_move d (fun _ => n)) : DoublingGameWin d := by
  exact DoublingGameOutcome.win d (fun _ => n) hm (doubling_game_equal_dist_loss k n)
