import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound

/-!
# qubit_row_dispersion_nonneg

Topic: quantum   Node: 41fa9ce1f4bc

Provenance: helper lemma. OP-3544, based on the compression objective of arXiv:2612.14414 Eq. (3). Row Gram matrices from the zero-diagonal rigidity argument, here evaluated at a minimum of total diagonal energy. IN-2187, experiments 65737, 65738, 65743, 65749, 65750, 65753 and 65755.

The row dispersion of any family in the definition is nonnegative.
-/

theorem qubit_row_dispersion_nonneg {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) : 0 ≤ qubit_row_dispersion A := by
  unfold qubit_row_dispersion
  refine Finset.sum_nonneg fun i _ => ?_
  dsimp only
  exact add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Complex.normSq_nonneg _))
