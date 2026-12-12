import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_transfer_append

Topic: graphs   Node: 21ae3d42e3dc

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

The transfer matrix of a concatenation of words is the product of their transfers in reverse order.
-/

open Polynomial in
theorem lu_transfer_append {F : Type} [Field F] (u v : List F) :
    lu_transfer (u ++ v) = lu_transfer v * lu_transfer u := by
  induction u with
  | nil => simp [lu_transfer]
  | cons a u ih => rw [List.cons_append, lu_transfer, ih, lu_transfer, Matrix.mul_assoc]
