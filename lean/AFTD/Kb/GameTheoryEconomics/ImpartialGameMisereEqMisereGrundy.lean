import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy

/-!
# impartial_game_misere_eq_misere_grundy

Topic: combinatorial_games   Node: 988f19ecc2c3

Provenance: helper lemma. arXiv:2612.25516 equation (2), step for Corollary 7.1

The two well-founded misère recursions in the game classifications have identical values.
-/

theorem impartial_game_misere_eq_misere_grundy {α : Type*} (G : ImpartialGame α) (x : α) :
    impartial_game_misere G x = impartial_game_misere_grundy G x := by
  rfl
