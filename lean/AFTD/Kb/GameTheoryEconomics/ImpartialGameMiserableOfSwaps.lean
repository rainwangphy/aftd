import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMiserable
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy

/-!
# impartial_game_miserable_of_swaps

Topic: combinatorial_games   Node: 4871641f3270

Provenance: helper lemma. arXiv:2612.25516 Definition 2.1, step for Corollary 7.1

A game with only swap positions is miserable.
-/

theorem impartial_game_miserable_of_swaps {α : Type*} (G : ImpartialGame α)
    (h : ∀ x, (impartial_game_grundy G x, impartial_game_misere G x) = (0,1) ∨
      (impartial_game_grundy G x, impartial_game_misere G x) = (1,0)) :
    impartial_game_miserable G := by
  intro x h₀ h₁
  exact ((h x).elim h₀ h₁).elim
