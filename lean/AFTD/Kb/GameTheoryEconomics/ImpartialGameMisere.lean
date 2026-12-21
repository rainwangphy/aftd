import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ImpartialGame
import AFTD.Kb.GameTheoryEconomics.Mex

/-!
# impartial_game_misere

Topic: combinatorial_games   Node: cd31fed206d2

Provenance: formalization of a published result. Source: arXiv:2612.25516 Section 2, equation (2)

For any type α, G : ImpartialGame α and x : α, define impartial_game_misere G x by well-founded recursion G.wf.fix. At a position x with some y satisfying G.moves x y, take mex of the set of recursive values at all legal options y (the range over the subtype of such y). At a position without legal options return 1.
-/

noncomputable def impartial_game_misere {α : Type*} (G : ImpartialGame α) (x : α) : ℕ := by
  classical
  exact G.wf.fix (fun z rec => if ∃ y, G.moves z y then
    mex (Set.range (fun m : {y // G.moves z y} => rec m.1 m.2)) else 1) x
