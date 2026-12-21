import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameDomestic
import AFTD.Kb.GameTheoryEconomics.ImpartialGameTame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy

/-!
# impartial_game_tame_domestic

Topic: combinatorial_games   Node: 38cb16586b78

Provenance: helper lemma. arXiv:2612.25516 Definition 2.1, step for Corollary 7.1

Every tame game is domestic.
-/

theorem impartial_game_tame_domestic {α : Type*} (G : ImpartialGame α) (h : impartial_game_tame G) :
    impartial_game_domestic G := by
  intro x r hr
  have hx := h x
  simp only [Prod.mk.injEq] at hx
  simp only [ne_eq, Prod.mk.injEq]
  omega
