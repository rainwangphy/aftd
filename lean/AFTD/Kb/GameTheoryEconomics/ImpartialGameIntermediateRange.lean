import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameDomestic
import AFTD.Kb.GameTheoryEconomics.ImpartialGameTame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMiserable
import AFTD.Kb.GameTheoryEconomics.ImpartialGamePet
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# impartial_game_intermediate_range

Topic: combinatorial_games   Node: baaa2260b8f6

Provenance: helper lemma. arXiv:2612.25516 Corollary 7.1, grouping the three equivalences in each row, step for Corollary 7.1

For an impartial game G and proposition R, require each of the following three conditions separately to be equivalent to R. They are domesticity without petness, tameness without petness and miserability without petness.
-/

def impartial_game_intermediate_range {α : Type*} (G : ImpartialGame α) (R : Prop) : Prop := ((impartial_game_domestic G ∧ ¬ impartial_game_pet G) ↔ R) ∧
  ((impartial_game_tame G ∧ ¬ impartial_game_pet G) ↔ R) ∧
  ((impartial_game_miserable G ∧ ¬ impartial_game_pet G) ↔ R)
