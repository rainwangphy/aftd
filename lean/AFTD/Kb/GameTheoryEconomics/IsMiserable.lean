import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsSwapPosition
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy

/-!
# IsMiserable

Topic: combinatorial_games   Node: d7e1561b6dd9

Provenance: formalization of a published result. Source: arXiv:2612.25516 Definition 2.1

An impartial game is miserable if for every non-swap position, an immediate move to a (0,1)-position exists if and only if an immediate move to a (1,0)-position exists.
-/

/-- Predicate asserting that an impartial game is miserable. -/
def IsMiserable {α : Type*} (G : ImpartialGame α) : Prop := ∀ x, ¬ is_swap_position G x →
    ((∃ y, G.moves x y ∧ impartial_game_grundy G y = 0 ∧ impartial_game_misere_grundy G y = 1) ↔
     (∃ y, G.moves x y ∧ impartial_game_grundy G y = 1 ∧ impartial_game_misere_grundy G y = 0))
