import AFTD.Prelude

/-!
# recaman_direct_counter_u

Topic: combinatorics   Node: 1d1b637b2059

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; explicit counterexample to a proposed matching shortcut.

The height sequence of the explicit 75-step sign walk in experiment 54735.
-/

def recaman_direct_counter_u : Fin 76 → ℤ := ![0,1,2,3,4,5,6,5,6,5,4,3,2,1,0,-1,0,1,0,-1,0,1,2,3,2,1,0,-1,-2,-3,-4,-5,-4,-5,-4,-3,-2,-3,-2,-1,-2,-3,-2,-1,0,1,0,1,0,-1,-2,-3,-2,-1,-2,-1,0,1,0,-1,0,1,0,1,2,3,2,1,2,3,4,5,4,5,6,7]
