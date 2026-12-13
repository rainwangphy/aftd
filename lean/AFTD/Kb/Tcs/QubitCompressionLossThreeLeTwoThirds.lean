import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossLeOfCommonZeroDiagonalBasis
import AFTD.Kb.Tcs.TracelessThreeByThreeUnitarilyZeroDiagonal

/-!
# qubit_compression_loss_three_le_two_thirds

Topic: quantum   Node: 2224b01415da

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit) guarantees a rank-two scalar compression (loss 0) only for at most n − 2 operators; OP-3544 conjectures that for n − 1 orthonormal traceless Hermitian operators the least loss is at most 2/n. This proves the bound for n = 3 (orthogonality of the two matrices is not needed).

For every pair A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ of Hermitian matrices with trace(A j) = 0 and trace(A j * A j) = 1 for every j, there exists Q : Matrix (Fin 3) (Fin 2) ℂ with Qᴴ * Q = 1 and qubit_compression_loss A Q ≤ 2 / 3.
-/

theorem qubit_compression_loss_three_le_two_thirds
    (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (htr : ∀ j, (A j).trace = 0) (h1 : ∀ j, (A j * A j).trace = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧ qubit_compression_loss A Q ≤ 2 / 3 := by
  obtain ⟨U, hU, hd⟩ := traceless_three_by_three_unitarily_zero_diagonal (A 0 + Complex.I • A 1) (by simp [htr])
  have hreal : ∀ j a, ((U.conjTranspose * A j * U) a a).im = 0 := by
    intro j a
    have hB : (U.conjTranspose * A j * U).IsHermitian := by
      have := hH j
      unfold Matrix.IsHermitian at this ⊢
      simp [Matrix.conjTranspose_mul, this, Matrix.mul_assoc]
    have h := hB.apply a a
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have hsplit : ∀ a, (U.conjTranspose * A 0 * U) a a + Complex.I * (U.conjTranspose * A 1 * U) a a = 0 := by
    intro a
    have := hd a
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using this
  have hzero : ∀ j a, (U.conjTranspose * A j * U) a a = 0 := by
    intro j a
    have hre := congrArg Complex.re (hsplit a)
    have him := congrArg Complex.im (hsplit a)
    simp [hreal] at hre him
    fin_cases j
    · exact Complex.ext hre (hreal 0 a)
    · exact Complex.ext him (hreal 1 a)
  have := qubit_compression_loss_le_of_common_zero_diagonal_basis 3 (by norm_num) A hH h1 U hU hzero
  norm_num at this
  exact this
