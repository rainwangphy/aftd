import AFTD.Prelude

/-!
# v4_perm1

Topic: graphs   Node: b021ef2e6b59

Provenance: formalization of a published result. Source: arXiv:2612.47691

The permutation (0 1)(2 3) in the Klein four-group on Fin 4.
-/

/-- The Klein four-group permutation (0 1)(2 3) on four elements. -/
def v4_perm1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
