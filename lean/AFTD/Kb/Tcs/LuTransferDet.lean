import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer

/-!
# lu_transfer_det

Topic: graphs   Node: 98c4cf0ae2d0

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

The determinant of the transfer matrix over F[X] of any list of increments equals minus one raised to its length.
-/

theorem lu_transfer_det {F : Type} [Field F] (w : List F) : (lu_transfer w).det = (-1) ^ w.length := by
  induction w with
  | nil => simp [lu_transfer]
  | cons a w ih =>
    rw [lu_transfer, Matrix.det_mul, ih, Matrix.det_fin_two]
    simp [pow_succ]
