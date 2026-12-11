import AFTD.Prelude
import AFTD.Kb.Tcs.QuantumSyncCorrelationMatricesFin
import AFTD.Kb.Tcs.QuantumNormalizedMatrixTrace

/-!
# quantum_sync_correlation_matrices_fin_zero

Topic: quantum   Node: b3815ec97d19

Provenance: helper lemma. arXiv:2612.09484, Def. 2.3

The real n x n zero matrix belongs to quantum_sync_correlation_matrices_fin n.
-/

/-- The real zero matrix is in the set of finite-dimensional synchronous quantum correlation moment matrices. -/
theorem quantum_sync_correlation_matrices_fin_zero (n : ℕ) :
    (0 : Matrix (Fin n) (Fin n) ℝ) ∈ quantum_sync_correlation_matrices_fin n := by
  dsimp [quantum_sync_correlation_matrices_fin]
  refine ⟨1, le_rfl, fun _ => 0, fun _ => IsStarProjection.zero _, ?_⟩
  intro i j
  simp [quantum_normalized_matrix_trace]
