import AFTD.Prelude

/-!
# v4_perm2

Topic: graphs   Node: 8503475dc66d

Provenance: formalization of a published result. Source: arXiv:2612.47691

The permutation (0 2)(1 3) in the Klein four-group on Fin 4.
-/

/-- The Klein four-group permutation (0 2)(1 3) on four elements. -/
def v4_perm2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
