import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameOutcome

/-!
# DoublingGameLoss

Topic: combinatorial_games   Node: 6fe8575d43b1

Provenance: original. Related work: arXiv:2612.34504 Sec. 6

A distribution d is a losing position (P-position) in the doubling game if every valid move leads to a winning position for the opponent, defined by DoublingGameOutcome false d.
-/

/-- A losing position in the doubling game. -/
def DoublingGameLoss {k : ℕ} (d : Fin k → ℕ) : Prop := DoublingGameOutcome false d
