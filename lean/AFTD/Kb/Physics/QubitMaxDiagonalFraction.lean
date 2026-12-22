import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal

/-!
# qubit_max_diagonal_fraction

Topic: quantum_mechanics   Node: 39b4bb0da699

Provenance: original. Related work: arXiv:2612.14414; open problem OP-4145 (candidate #72254)

For any natural number n and any family A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ, qubit_max_diagonal_fraction n A is the supremum over all unitary matrices U of the diagonal energy fraction (1 / (n - 1)) * ∑_{i, k} |(U* A_i U)_{kk}|².
-/

/-- The maximum fraction of diagonal energy retained by the best projective basis for a family of observables. -/
noncomputable def qubit_max_diagonal_fraction (n : ℕ)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) : ℝ := sSup { f : ℝ | ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 ∧
    f = (1 / ((n : ℝ) - 1)) * QFlat.diagMass (QFlat.changeBasis A U) }
