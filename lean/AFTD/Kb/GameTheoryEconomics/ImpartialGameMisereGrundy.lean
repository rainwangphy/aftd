import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Mex
import AFTD.Kb.GameTheoryEconomics.ImpartialGame

/-!
# impartial_game_misere_grundy

Topic: combinatorial_games   Node: ffff036e28ea

Provenance: formalization of a published result. Source: arXiv:2612.25516 equation (2)

The misère Sprague-Grundy function of an impartial game takes value 1 at terminal positions, and at nonterminal positions assigns the mex of the misère Sprague-Grundy values of its legal options.
-/

/-- Misère Sprague-Grundy function of an impartial game. -/
noncomputable def impartial_game_misere_grundy {α : Type*} (G : ImpartialGame α) (x : α) : ℕ := open scoped Classical in
  G.wf.fix (fun x rec =>
    if ∃ y, G.moves x y then
      mex (Set.range (fun (m : {y // G.moves x y}) => rec m.1 m.2))
    else 1) x
