import AFTD.Prelude

/-!
# v4_perm3

Topic: graphs   Node: 990d75a2d939

Provenance: formalization of a published result. Source: arXiv:2612.47691

The permutation (0 3)(1 2) in the Klein four-group on Fin 4.
-/

/-- The Klein four-group permutation (0 3)(1 2) on four elements. -/
def v4_perm3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
