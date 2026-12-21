import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGameDomestic
import AFTD.Kb.GameTheoryEconomics.ImpartialGameTame
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMiserable
import AFTD.Kb.GameTheoryEconomics.ImpartialGamePet
import AFTD.Kb.GameTheoryEconomics.ImpartialGameIntermediateRange
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# impartial_game_intermediate_range_of_classification

Topic: combinatorial_games   Node: 1f3321d2f77e

Provenance: helper lemma. arXiv:2612.25516 Corollary 7.1, step for Corollary 7.1

If petness is equivalent to P and each of domesticity, tameness and miserability to D, the three non-pet differences all have range R whenever D and not P is equivalent to R.
-/

theorem impartial_game_intermediate_range_of_classification {α : Type*} (G : ImpartialGame α) (P D R : Prop)
    (hp : impartial_game_pet G ↔ P)
    (hd : impartial_game_domestic G ↔ D)
    (ht : impartial_game_tame G ↔ D)
    (hm : impartial_game_miserable G ↔ D)
    (hr : D ∧ ¬ P ↔ R) :
    impartial_game_intermediate_range G R := by
  unfold impartial_game_intermediate_range
  rw [hp, hd, ht, hm]
  exact ⟨hr, hr, hr⟩
