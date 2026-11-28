import AFTD.Prelude

/-!
# grid_five_seven_minimum_representative

Topic: combinatorics   Node: a48b46543391

Provenance: helper lemma. OP-1867: six minimum-layer representatives from experiment 43983; arXiv:2611.19635, section 6.

Six explicit five-by-seven binary layers, encoded by their seven five-bit columns.
-/

def grid_five_seven_minimum_representative : Fin 6 → Fin 5 → Fin 7 → Bool := fun i x y => ((![![3,3,12,21,22,25,26], ![3,5,9,14,18,20,25], ![3,5,9,14,18,21,28], ![3,5,10,12,19,22,25], ![3,5,10,13,19,22,24], ![3,5,10,13,22,24,25]] : Fin 6 → Fin 7 → ℕ) i y).testBit x.val
