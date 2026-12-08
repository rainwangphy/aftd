import AFTD.Prelude

/-!
# recaman_sharp_sign_block

Topic: combinatorics   Node: b23d1b28644f

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; finite sign walks and exact witness windows.

The shorter sign block is −+++ and the longer sign block is −−++++−+++.
-/

def recaman_sharp_sign_block : Bool → List Bool
  | false => [false,true,true,true]
  | true => [false,false,true,true,true,true,false,true,true,true]
