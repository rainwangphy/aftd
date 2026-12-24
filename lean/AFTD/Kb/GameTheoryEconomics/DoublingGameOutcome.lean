import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingGameMove

/-!
# DoublingGameOutcome

Topic: combinatorial_games   Node: 7f64af837b9e

Provenance: original. Related work: arXiv:2612.34504 Sec. 6

The game-theoretic value predicate for the doubling game: DoublingGameOutcome true d means d is a winning position (N-position), and DoublingGameOutcome false d means d is a losing position (P-position).
-/

/-- Game-theoretic outcome of a distribution in the doubling game: true for win (N-position), false for loss (P-position). -/
inductive DoublingGameOutcome {k : ℕ} : Bool → (Fin k → ℕ) → Prop where
  | win (d d' : Fin k → ℕ) (h : doubling_game_move d d')
        (hl : DoublingGameOutcome false d') : DoublingGameOutcome true d
  | loss (d : Fin k → ℕ) (h : ∀ d', doubling_game_move d d' → DoublingGameOutcome true d') :
        DoublingGameOutcome false d
