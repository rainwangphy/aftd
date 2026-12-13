import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_compression_loss_nonneg

Topic: quantum   Node: 4ea25986edd7

Provenance: helper lemma. sanity lemma for the definition qubit_compression_loss (OP-3544)

For every family A : ι → Matrix n n ℂ and every Q : Matrix n (Fin 2) ℂ (ι, n finite types), 0 ≤ qubit_compression_loss A Q.
-/

theorem qubit_compression_loss_nonneg {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℂ) (Q : Matrix n (Fin 2) ℂ) : 0 ≤ qubit_compression_loss A Q := by
  unfold qubit_compression_loss
  refine Finset.sum_nonneg fun j _ => ?_
  generalize (Q.conjTranspose * A j * Q - ((Q.conjTranspose * A j * Q).trace / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = X
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_
  have : (star (X k i) * X k i).re = Complex.normSq (X k i) := by
    simp [Complex.normSq_apply]
  rw [this]; exact Complex.normSq_nonneg _
