import AFTD.Prelude
import AFTD.Kb.Tcs.StdBasisProjector

/-!
# std_basis_projector_rank_le_one

Topic: quantum   Node: dcc069897dbf

Provenance: helper lemma. arXiv:2612.14414, Proposition 3

For every basis index a in Fin n, the rank of the standard basis projector F_a is at most 1.
-/

/-- The rank of each standard basis projector is at most 1. -/
theorem std_basis_projector_rank_le_one {n : ℕ} (a : Fin n) : (std_basis_projector a).rank ≤ 1 := by
  dsimp [std_basis_projector]
  rw [Matrix.rank_diagonal]
  simp
