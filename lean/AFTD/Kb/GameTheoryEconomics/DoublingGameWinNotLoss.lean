import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameWin
import AFTD.Kb.GameTheoryEconomics.DoublingGameLoss
import AFTD.Kb.GameTheoryEconomics.DoublingGameMove
import AFTD.Kb.GameTheoryEconomics.DoublingGameOutcome

/-!
# doubling_game_win_not_loss

Topic: combinatorial_games   Node: 18fcce389155

Provenance: helper lemma. arXiv:2612.34504 Sec. 6

In the doubling game on k fields, no token distribution can simultaneously be a winning position and a losing position.
-/

lemma doubling_game_win_not_loss_aux {k : ℕ} {b : Bool} {d : Fin k → ℕ}
    (h : DoublingGameOutcome b d) : DoublingGameOutcome (!b) d → False := by
  induction h with
  | win d d' hmove hloss ih =>
    intro h_opp
    cases h_opp with
    | loss _ h_all =>
      exact ih (h_all d' hmove)
  | loss d h_all ih =>
    intro h_opp
    cases h_opp with
    | win _ d' hmove hloss =>
      exact ih d' hmove hloss

/-- Winning and losing positions are mutually exclusive in the doubling game. -/
theorem doubling_game_win_not_loss {k : ℕ} {d : Fin k → ℕ} (hw : DoublingGameWin d) :
    DoublingGameLoss d → False := by
  exact doubling_game_win_not_loss_aux hw
