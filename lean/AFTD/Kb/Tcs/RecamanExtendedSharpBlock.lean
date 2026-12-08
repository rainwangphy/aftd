import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanSharpSignBlock

/-!
# recaman_extended_sharp_block

Topic: combinatorics   Node: 5e8d04384724

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §§5, 7 and 9.

The extended block alphabet adds a single rise to the two sharp sign blocks.
-/

def recaman_extended_sharp_block : Option Bool → List Bool
  | none => [true]
  | some b => recaman_sharp_sign_block b
