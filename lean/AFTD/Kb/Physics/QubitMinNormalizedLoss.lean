import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_min_normalized_loss

Topic: quantum_mechanics   Node: a1560f9e3c45

Provenance: original. Related work: arXiv:2612.14414; open problem OP-4145 (candidate #72254)

For any natural number n and any family A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ, qubit_min_normalized_loss n A is the infimum over all complex n by 2 matrices Q with Qᴴ * Q = 1 of (n / 2) * qubit_compression_loss A Q.
-/

/-- The normalized minimum qubit compression loss over all orthonormal two-frames. -/
noncomputable def qubit_min_normalized_loss (n : ℕ)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ) : ℝ := sInf { z : ℝ | ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
    z = ((n : ℝ) / 2) * qubit_compression_loss A Q }
