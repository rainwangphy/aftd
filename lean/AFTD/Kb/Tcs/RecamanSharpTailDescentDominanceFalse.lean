import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSharpTailDescentDominanceProperty
import AFTD.Kb.Tcs.RecamanExtendedSharpBlockConcatenation
import AFTD.Kb.Tcs.RecamanExtendedSharpBlock

/-!
# recaman_sharp_tail_descent_dominance_false

Topic: combinatorics   Node: 0508004171ae

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

Appending one descent can increase the optimal witness surplus obtainable from future sharp blocks by more than one.
-/

theorem recaman_sharp_tail_descent_dominance_false : ¬ recaman_sharp_tail_descent_dominance_property := by
  let p : List Bool := [false,false,false,true,false,true,true,true,true,false,false,true,true,false,false,true,true,true,true]
  let q : List (Option Bool) := [none,some true]
  have upper : RecamanSharp.bonusBound 4 p 1=true := by
    set_option maxRecDepth 32768 in
      decide +kernel
  have lower : RecamanSharp.score (p++[false]) (q.flatMap recaman_extended_sharp_block) =
      (q.flatMap recaman_extended_sharp_block).count false+3 := by decide +kernel
  intro hyp
  obtain ⟨b,ineq⟩ := hyp p q
  dsimp only at ineq
  have bound := RecamanSharp.bonus_bound_sound upper b
  omega
