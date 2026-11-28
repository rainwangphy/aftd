import AFTD.Prelude
import AFTD.Kb.Cube11CyclicResidueColor

/-!
# cube11_cyclic_boxfree_coloring

Topic: tcs   Node: 26f7b72c989c

Provenance: helper lemma. Cyclic eleven-cube construction found in experiment 44052 and independently checked in experiments 44056 and 44058, for OP-1866.

The binary coloring of the 11 by 11 by 11 grid determined by whether the sum of the three coordinates modulo eleven is one of 1, 3, 4, 5, 9.
-/

def cube11_cyclic_boxfree_coloring (z y x : Fin 11) : Bool := cube11_cyclic_residue_color ((z.val : ZMod 11) + (y.val : ZMod 11) + (x.val : ZMod 11))
