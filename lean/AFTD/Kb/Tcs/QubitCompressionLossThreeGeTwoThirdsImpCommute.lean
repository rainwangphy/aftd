import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.TracelessThreeByThreeUnitarilyZeroDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossThreeLeTwoThirds
import AFTD.Kb.Tcs.QubitCompressionLossThreeRigidityOfTotalEnergy

/-!
# qubit_compression_loss_three_ge_two_thirds_imp_commute

Topic: quantum   Node: 9fc67a556fc1

Provenance: original. Related work: arXiv:2612.14414 (Rank-two scalar compressions and the dimension threshold for a correctable qubit), Proposition 3 gives the diagonal algebra as the example without a rank-two scalar compression. OP-3544 conjectures rigidity: the least loss 2/n is reached only by commuting families. This is the rigidity half for n = 3; the paper has nothing on it.

For every pair A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ of Hermitian matrices with trace(A j) = 0 for every j and trace(A i * A j) = 1 if i = j and 0 otherwise (for all i, j): if 2 / 3 ≤ qubit_compression_loss A Q for every Q : Matrix (Fin 3) (Fin 2) ℂ with Qᴴ * Q = 1, then A 0 * A 1 = A 1 * A 0.
-/

-- none

theorem qubit_compression_loss_three_ge_two_thirds_imp_commute
    (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (htr : ∀ j, (A j).trace = 0) (horth : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hge : ∀ Q : Matrix (Fin 3) (Fin 2) ℂ, Q.conjTranspose * Q = 1 → 2 / 3 ≤ qubit_compression_loss A Q) :
    A 0 * A 1 = A 1 * A 0 := by
  refine qubit_compression_loss_three_rigidity_of_total_energy A hH htr ?_ hge
  simp [horth]
