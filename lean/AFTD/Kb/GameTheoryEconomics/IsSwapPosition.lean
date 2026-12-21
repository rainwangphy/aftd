import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# is_swap_position

Topic: combinatorial_games   Node: cfb56ca0a0b0

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 2

A position in an impartial game is a swap position if its normal and misère Sprague-Grundy values are (0, 1) or (1, 0).
-/

/-- Predicate asserting that a position is a swap position. -/
def is_swap_position {α : Type*} (G : ImpartialGame α) (x : α) : Prop := (impartial_game_grundy G x = 0 ∧ impartial_game_misere_grundy G x = 1) ∨
   (impartial_game_grundy G x = 1 ∧ impartial_game_misere_grundy G x = 0)
