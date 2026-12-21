import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Mex
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# impartial_game_grundy

Topic: combinatorial_games   Node: 9c3aa8c1264b

Provenance: formalization of a published result. Source: arXiv:2612.25516 equation (1)

The normal Sprague-Grundy function of an impartial game assigns to each position the mex of the Sprague-Grundy values of its legal options.
-/

/-- Normal Sprague-Grundy function of an impartial game. -/
noncomputable def impartial_game_grundy {α : Type*} (G : ImpartialGame α) (x : α) : ℕ := G.wf.fix (fun x rec => mex (Set.range (fun (m : {y // G.moves x y}) => rec m.1 m.2))) x
