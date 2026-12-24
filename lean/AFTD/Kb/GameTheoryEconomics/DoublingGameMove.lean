import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.DoublingStep

/-!
# doubling_game_move

Topic: combinatorial_games   Node: 5bcee9b9be3a

Provenance: formalization of a published result. Source: arXiv:2612.34504 Sec. 1.1

In the doubling game on k fields, doubling_game_move d d' holds if d' is obtained from d by a valid doubling move from field i to field j, where d j < d i, 1 ≤ d j, and d' = doubling_step d i j.
-/

/-- A valid doubling move from field i to field j on a token distribution d. -/
def doubling_game_move {k : ℕ} (d d' : Fin k → ℕ) : Prop := ∃ (i j : Fin k), i ≠ j ∧ d j < d i ∧ 1 ≤ d j ∧ d' = doubling_step d i j
