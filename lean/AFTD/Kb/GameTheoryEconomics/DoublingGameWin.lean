import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameOutcome

/-!
# DoublingGameWin

Topic: combinatorial_games   Node: 58758e2e8b54

Provenance: original. Related work: arXiv:2612.34504 Sec. 6

A distribution d is a winning position (N-position) in the doubling game if the player to move can force a win in finitely many steps, defined by DoublingGameOutcome true d.
-/

/-- A winning position in the doubling game. -/
def DoublingGameWin {k : ℕ} (d : Fin k → ℕ) : Prop := DoublingGameOutcome true d
