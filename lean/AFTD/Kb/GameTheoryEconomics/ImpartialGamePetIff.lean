import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGamePet
import AFTD.Kb.GameTheoryEconomics.IsPet
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereEqMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisereGrundy
import AFTD.Kb.GameTheoryEconomics.ImpartialGameMisere

/-!
# impartial_game_pet_iff

Topic: combinatorial_games   Node: a0c618cf9f24

Provenance: helper lemma. arXiv:2612.25516 Definition 2.1, step for Corollary 7.1

The pair formulation of petness agrees with the coordinate formulation at every position.
-/

theorem impartial_game_pet_iff {α : Type*} (G : ImpartialGame α) :
    impartial_game_pet G ↔ IsPet G := by
  unfold impartial_game_pet IsPet
  apply forall_congr'
  intro x
  simp only [impartial_game_misere_eq_misere_grundy, Prod.mk.injEq]
  apply or_congr_right
  apply or_congr_right
  constructor
  · rintro ⟨r, hr, hx, hy⟩
    exact ⟨hx.trans hy.symm, hx.symm ▸ hr⟩
  · rintro ⟨h, h2⟩
    exact ⟨_, h2, rfl, h.symm⟩
