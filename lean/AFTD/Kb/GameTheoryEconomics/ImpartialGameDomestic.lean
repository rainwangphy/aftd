import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere

/-!
# impartial_game_domestic

Topic: combinatorial_games   Node: 7cece20bca9b

Provenance: formalization of a published result. Source: arXiv:2612.25516 Definition 2.1

For a type α and G : ImpartialGame α, write the value pair at x for (impartial_game_grundy G x, impartial_game_misere G x). G is domestic if and only if for every position x and every natural r ≥ 2 its pair differs from (0,r) and from (r,0).
-/

def impartial_game_domestic {α : Type*} (G : ImpartialGame α) : Prop := ∀ x (r : ℕ), 2 ≤ r →
  (impartial_game_grundy G x, impartial_game_misere G x) ≠ (0,r) ∧
  (impartial_game_grundy G x, impartial_game_misere G x) ≠ (r,0)
