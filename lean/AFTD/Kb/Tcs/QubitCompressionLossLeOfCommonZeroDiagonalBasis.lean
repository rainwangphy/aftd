import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossLeOfZeroDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj

/-!
# qubit_compression_loss_le_of_common_zero_diagonal_basis

Topic: quantum   Node: 1f63e5a58e99

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit) gives exact rank-two scalar compressions (loss 0) for at most n − 2 operators and shows the diagonal algebra has none; OP-3544 conjectures that at n − 1 orthonormal traceless Hermitian operators the least loss never exceeds 2/n. This proves that bound whenever the family has a common orthonormal basis in which all its diagonals vanish (no tracelessness or orthogonality needed).

For every natural number n ≥ 2, every family A : Fin (n − 1) → Matrix (Fin n) (Fin n) ℂ of Hermitian matrices with trace(A j * A j) = 1 for every j, and every U : Matrix (Fin n) (Fin n) ℂ with Uᴴ * U = 1 such that every diagonal entry (Uᴴ * A j * U) a a is 0 (for all j and a), there exists Q : Matrix (Fin n) (Fin 2) ℂ with Qᴴ * Q = 1 and qubit_compression_loss A Q ≤ 2 / n.
-/

theorem qubit_compression_loss_le_of_common_zero_diagonal_basis (n : ℕ) (hn : 2 ≤ n)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (h1 : ∀ j, (A j * A j).trace = 1)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1)
    (hd : ∀ j a, (U.conjTranspose * A j * U) a a = 0) :
    ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧ qubit_compression_loss A Q ≤ 2 / (n : ℝ) := by
  have hU' : U * U.conjTranspose = 1 := by
    exact mul_eq_one_comm.mp hU
  obtain ⟨Q, hQ, hle⟩ := qubit_compression_loss_le_of_zero_diagonal n hn (fun j => U.conjTranspose * A j * U)
    (fun j => by
      have := hH j
      unfold Matrix.IsHermitian at this ⊢
      simp [Matrix.conjTranspose_mul, this, Matrix.mul_assoc]) hd
    (fun j => by
      have : U.conjTranspose * A j * U * (U.conjTranspose * A j * U) = U.conjTranspose * (A j * A j) * U := by
        calc U.conjTranspose * A j * U * (U.conjTranspose * A j * U)
            = U.conjTranspose * A j * (U * U.conjTranspose) * A j * U := by simp only [Matrix.mul_assoc]
          _ = U.conjTranspose * (A j * A j) * U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_cycle, hU', Matrix.one_mul]; exact h1 j)
  refine ⟨U * Q, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ U, hU, Matrix.one_mul, hQ]
  · rw [← qubit_compression_loss_unitary_conj]; exact hle
