import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere

/-!
# impartial_game_miserable

Topic: combinatorial_games   Node: 166ae27ca785

Provenance: formalization of a published result. Source: arXiv:2612.25516 Definition 2.1

For a type α and G : ImpartialGame α, write the value pair at x for (impartial_game_grundy G x, impartial_game_misere G x). G is miserable if and only if for every position x with value pair different from both (0,1) and (1,0), there exists a y with G.moves x y and pair (0,1) if and only if there exists a y with G.moves x y and pair (1,0). The two options can be different.
-/

def impartial_game_miserable {α : Type*} (G : ImpartialGame α) : Prop := ∀ x,
  (impartial_game_grundy G x, impartial_game_misere G x) ≠ (0,1) →
  (impartial_game_grundy G x, impartial_game_misere G x) ≠ (1,0) →
  ((∃ y, G.moves x y ∧ (impartial_game_grundy G y, impartial_game_misere G y) = (0,1)) ↔
   (∃ y, G.moves x y ∧ (impartial_game_grundy G y, impartial_game_misere G y) = (1,0)))
