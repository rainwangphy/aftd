import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitFiveGeneratorsDiagonalFloor

/-!
# not_qubit_minimum_diagonal_commutator_energy

Topic: quantum   Node: ac3e220e326b

Provenance: original. Related work: OP-3544, IN-2261. The sharp critical-dimension compression problem is motivated by the loss in arXiv:2612.14414 equation (3). This proposed route uses the commutators of the original matrices, with no commutators against their diagonal parts. Experiments 67087, 67112, 67114.

The following universal claim is false. For every n≥4 and every family A of n−1 trace-orthonormal traceless Hermitian complex n by n matrices, suppose that the standard basis globally minimizes the summed squared moduli D of all diagonal entries over simultaneous unitary changes of basis. Then the sum over all ordered pairs i,j of the squared Frobenius norms of A_i A_j−A_j A_i is at least 6nD.
-/

theorem not_qubit_minimum_diagonal_commutator_energy :
    ¬ (∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    6 * (n:ℝ) * QFlat.diagMass A ≤ (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re)) := by
  intro h
  obtain ⟨A,ha,ht,hg,hd,hm,hc⟩ := qubit_five_generators_diagonal_floor
  have g := h 6 (by decide) A ha ht hg hm
  rw [hd,hc] at g
  norm_num at g
