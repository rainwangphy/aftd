import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_compression_loss_unitary_conj

Topic: quantum   Node: a083fcdadd42

Provenance: helper lemma. sanity lemma for the definition qubit_compression_loss (OP-3544): a change of basis of the family is a change of frame

For every family A : ι → Matrix n n ℂ, every U : Matrix n n ℂ and every Q : Matrix n (Fin 2) ℂ, the loss of the conjugated family j ↦ Uᴴ * A j * U at Q equals the loss of A at U * Q.
-/

theorem qubit_compression_loss_unitary_conj {ι n : Type*} [Fintype ι] [Fintype n]
    (A : ι → Matrix n n ℂ) (U : Matrix n n ℂ) (Q : Matrix n (Fin 2) ℂ) :
    qubit_compression_loss (fun j => U.conjTranspose * A j * U) Q = qubit_compression_loss A (U * Q) := by
  unfold qubit_compression_loss
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
