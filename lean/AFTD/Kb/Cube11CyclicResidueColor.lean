import AFTD.Prelude

/-!
# cube11_cyclic_residue_color

Topic: tcs   Node: f46246049d1e

Provenance: helper lemma. Cyclic coloring discovered in experiment 44052 and checked in 44054, 44056 and 44058 for OP-1866.

The binary cyclic coloring of the residues modulo eleven by the set {1, 3, 4, 5, 9}.
-/

def cube11_cyclic_residue_color (t : ZMod 11) : Bool := decide (t ∈ ({1, 3, 4, 5, 9} : Finset (ZMod 11)))
