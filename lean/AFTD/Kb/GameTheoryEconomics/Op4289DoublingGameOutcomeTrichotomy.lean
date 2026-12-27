import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameWin
import AFTD.Kb.GameTheoryEconomics.DoublingGameLoss
import AFTD.Kb.GameTheoryEconomics.DoublingGameDraw
import AFTD.Kb.GameTheoryEconomics.DoublingGameWinNotLoss

/-!
# op_4289_doubling_game_outcome_trichotomy

Topic: combinatorial_games   Node: ec7165771155

Provenance: original. Related work: arXiv:2612.34504 Sec. 6, question 3 -- Fair balancing of numbers under the doubling rule

In the two-player doubling equalization game on k fields, every token distribution d has a unique game-theoretic outcome: exactly one of DoublingGameWin d, DoublingGameLoss d, or DoublingGameDraw d holds.
-/

/-- In the two-player doubling equalization game on k fields, every token distribution has a unique outcome among winning, losing, and drawn. -/
theorem op_4289_doubling_game_outcome_trichotomy (k : ℕ) (d : Fin k → ℕ) :
    (DoublingGameWin d ∧ ¬ DoublingGameLoss d ∧ ¬ DoublingGameDraw d) ∨
    (DoublingGameLoss d ∧ ¬ DoublingGameWin d ∧ ¬ DoublingGameDraw d) ∨
    (DoublingGameDraw d ∧ ¬ DoublingGameWin d ∧ ¬ DoublingGameLoss d) := by
  unfold DoublingGameDraw
  by_cases hw : DoublingGameWin d
  · have hl : ¬ DoublingGameLoss d := fun h => doubling_game_win_not_loss hw h
    exact Or.inl ⟨hw, hl, fun h => h.1 hw⟩
  · by_cases hl : DoublingGameLoss d
    · exact Or.inr (Or.inl ⟨hl, hw, fun h => h.2 hl⟩)
    · exact Or.inr (Or.inr ⟨⟨hw, hl⟩, hw, hl⟩)
