import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameWin
import AFTD.Kb.GameTheoryEconomics.DoublingGameLoss

/-!
# DoublingGameDraw

Topic: combinatorial_games   Node: adf386345fad

Provenance: original. Related work: arXiv:2612.34504 Sec. 6

A distribution d is a drawn position in the doubling game if it is neither a winning position (DoublingGameWin d) nor a losing position (DoublingGameLoss d).
-/

/-- A drawn position in the doubling game. -/
def DoublingGameDraw {k : ℕ} (d : Fin k → ℕ) : Prop := ¬ DoublingGameWin d ∧ ¬ DoublingGameLoss d
