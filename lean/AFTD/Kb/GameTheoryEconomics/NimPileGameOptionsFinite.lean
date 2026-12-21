import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NimPileGame
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# nim_pile_game_options_finite

Topic: combinatorial_games   Node: fd417fbba3f2

Provenance: helper lemma. arXiv:2612.25516 Section 2, step for Corollary 7.1

The option set at every position in any of the four games is finite.
-/

theorem nim_pile_game_options_finite (n k : ℕ) (e s : Bool) (x : Fin n → ℕ) :
    {y | (nim_pile_game n k e s).moves x y}.Finite := by
  apply (Set.finite_Iic x).subset
  intro y hy
  exact hy.1
