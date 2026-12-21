import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# IsPet

Topic: combinatorial_games   Node: 0ddbf5913a2c

Provenance: formalization of a published result. Source: arXiv:2612.25516 Definition 2.1

An impartial game is pet if every position has normal and misère Sprague-Grundy values equal to (0, 1), (1, 0), or (r, r) with r ≥ 2.
-/

/-- Predicate asserting that an impartial game is pet. -/
def IsPet {α : Type*} (G : ImpartialGame α) : Prop := ∀ x, (impartial_game_grundy G x = 0 ∧ impartial_game_misere_grundy G x = 1) ∨
       (impartial_game_grundy G x = 1 ∧ impartial_game_misere_grundy G x = 0) ∨
       (impartial_game_grundy G x = impartial_game_misere_grundy G x ∧ 2 ≤ impartial_game_grundy G x)
