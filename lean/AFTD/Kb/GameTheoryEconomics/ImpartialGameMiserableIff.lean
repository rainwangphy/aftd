import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMiserable
import AFTD.Kb.GameTheoryEconomics.IsMiserable
import AFTD.Kb.GameTheoryEconomics.IsSwapPosition
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereEqMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere

/-!
# impartial_game_miserable_iff

Topic: combinatorial_games   Node: 27b550bc9a39

Provenance: helper lemma. arXiv:2612.25516 Definition 2.1, step for Corollary 7.1

The pair formulation of miserability agrees with the formulation using the swap predicate.
-/

theorem impartial_game_miserable_iff {α : Type*} (G : ImpartialGame α) :
    impartial_game_miserable G ↔ IsMiserable G := by
  simp only [impartial_game_miserable, IsMiserable, is_swap_position, ne_eq,
    Prod.mk.injEq, impartial_game_misere_eq_misere_grundy, not_or, and_imp]
