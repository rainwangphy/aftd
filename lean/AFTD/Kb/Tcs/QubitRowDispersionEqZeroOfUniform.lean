import AFTD.Prelude
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound

/-!
# qubit_row_dispersion_eq_zero_of_uniform

Topic: quantum   Node: 822e3429c04a

Provenance: helper lemma. OP-3544, based on the compression objective of arXiv:2612.14414 Eq. (3). Row Gram matrices from the zero-diagonal rigidity argument, here evaluated at a minimum of total diagonal energy. IN-2187, experiments 65737, 65738, 65743, 65749, 65750, 65753 and 65755.

If every W_i in the definition of qubit_row_dispersion is the identity, then the row dispersion is zero.
-/

theorem qubit_row_dispersion_eq_zero_of_uniform {n : ℕ}
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hu : ∀ i : Fin n,
      let B : Matrix (Fin (n-1)) (Fin n) ℂ := Matrix.of fun j k => QFlat.off (A j) i k
      Matrix.single i i (1:ℂ) + (n:ℂ) • (B.conjTranspose * B) = 1) :
    qubit_row_dispersion A = 0 := by
  unfold qubit_row_dispersion
  refine Finset.sum_eq_zero fun i _ => ?_
  dsimp only
  have e := hu i
  dsimp only at e
  simp [e]
