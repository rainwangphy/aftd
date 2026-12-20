import AFTD.Prelude

/-!
# perm_pattern_132546

Topic: combinatorics   Node: a6c7116f9d46

Provenance: formalization of a published result. Source: arXiv:2612.26975

The permutation 132546 in Equiv.Perm (Fin 6), defined as the product of transpositions Equiv.swap 1 2 * Equiv.swap 3 4.
-/

/-- The permutation pattern 132546 in Equiv.Perm (Fin 6). -/
def perm_pattern_132546 : Equiv.Perm (Fin 6) := Equiv.swap 1 2 * Equiv.swap 3 4
