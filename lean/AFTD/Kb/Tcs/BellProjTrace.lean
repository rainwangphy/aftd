import AFTD.Prelude
import AFTD.Kb.Tcs.BellProj

/-!
# bell_proj_trace

Topic: quantum   Node: 7b0b0b760437

Provenance: helper lemma. arXiv:2612.48981 Sec II.1

The trace of the d-dimensional Bell state projector is 1 for any positive dimension d.
-/

/-- The trace of the d-dimensional Bell projector is 1 for any positive dimension d. -/
theorem bell_proj_trace (d : ℕ) (hd : 0 < d) : (bell_proj d).trace = 1 := by
  dsimp [Matrix.trace, Matrix.diag, bell_proj]
  simp only [and_self_iff]
  rw [Fintype.sum_prod_type]
  simp
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact mul_inv_cancel₀ hd_ne
