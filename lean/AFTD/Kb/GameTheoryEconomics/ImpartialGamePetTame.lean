import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGamePet
import AFTD.Kb.GameTheoryEconomics.ImpartialGameTame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy

/-!
# impartial_game_pet_tame

Topic: combinatorial_games   Node: ecafffdb44e2

Provenance: helper lemma. arXiv:2612.25516 Definition 2.1, step for Corollary 7.1

Every pet game is tame.
-/

theorem impartial_game_pet_tame {α : Type*} (G : ImpartialGame α) (h : impartial_game_pet G) :
    impartial_game_tame G := by
  intro x
  rcases h x with h | h | ⟨r, _, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm))
