import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere
import AFTD.Kb.GameTheoryEconomics.MexEmpty
import AFTD.Kb.GameTheoryEconomics.Mex

/-!
# impartial_game_terminal_values

Topic: combinatorial_games   Node: e953b546f1b9

Provenance: helper lemma. arXiv:2612.25516 Section 2, equations (1) and (2), step for Corollary 7.1

The normal and misère values at every terminal position are zero and one, respectively.
-/

theorem impartial_game_terminal_values {α : Type*} (G : ImpartialGame α) (x : α) (h : ∀ y, ¬ G.moves x y) :
    impartial_game_grundy G x = 0 ∧ impartial_game_misere G x = 1 := by
  constructor
  · unfold impartial_game_grundy
    rw [WellFounded.fix_eq]
    have : IsEmpty {y // G.moves x y} := ⟨fun m => h m.1 m.2⟩
    rw [Set.range_eq_empty, mex_empty]
  · unfold impartial_game_misere
    rw [WellFounded.fix_eq]
    simp [h]
