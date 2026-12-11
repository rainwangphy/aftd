import AFTD.Prelude
import AFTD.Kb.Tcs.StdBasisProjector

/-!
# sum_std_basis_projector

Topic: quantum   Node: be4f344f4561

Provenance: helper lemma. arXiv:2612.14414, Proposition 3

The sum of all standard basis projectors F_a over a from 0 to n-1 equals the identity matrix I_n.
-/

/-- The standard basis projectors sum to the identity matrix. -/
theorem sum_std_basis_projector (n : ℕ) : ∑ a : Fin n, std_basis_projector a = 1 := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp [std_basis_projector, Matrix.diagonal_apply]
