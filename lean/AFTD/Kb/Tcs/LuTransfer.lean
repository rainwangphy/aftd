import AFTD.Prelude

/-!
# lu_transfer

Topic: graphs   Node: c7a08f64929c

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

For a field F, lu_transfer maps a list of increments in F to a matrix over F[X]. Starting at the identity, left multiply by [[aX,1],[1,0]] for each successive entry a in the list.
-/

open Polynomial in
noncomputable def lu_transfer {F : Type} [Field F] : List F → Matrix (Fin 2) (Fin 2) F[X]
  | [] => 1
  | a :: l => lu_transfer l * !![C a * X, 1; 1, 0]
