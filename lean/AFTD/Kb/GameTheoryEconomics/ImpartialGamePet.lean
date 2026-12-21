import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere

/-!
# impartial_game_pet

Topic: combinatorial_games   Node: b4ef7d422e16

Provenance: formalization of a published result. Source: arXiv:2612.25516 Definition 2.1

For a type α and G : ImpartialGame α, write the value pair at x for (impartial_game_grundy G x, impartial_game_misere G x). G is pet if and only if at every position x the pair equals (0,1), equals (1,0), or equals (r,r) for some natural r ≥ 2.
-/

def impartial_game_pet {α : Type*} (G : ImpartialGame α) : Prop := ∀ x,
  (impartial_game_grundy G x, impartial_game_misere G x) = (0,1) ∨
  (impartial_game_grundy G x, impartial_game_misere G x) = (1,0) ∨
  ∃ r : ℕ, 2 ≤ r ∧ (impartial_game_grundy G x, impartial_game_misere G x) = (r,r)
