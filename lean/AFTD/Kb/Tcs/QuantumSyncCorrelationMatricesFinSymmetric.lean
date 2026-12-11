import AFTD.Prelude
import AFTD.Kb.Tcs.QuantumSyncCorrelationMatricesFin
import AFTD.Kb.Tcs.QuantumNormalizedMatrixTrace

/-!
# quantum_sync_correlation_matrices_fin_symmetric

Topic: quantum   Node: 6d7151765313

Provenance: formalization of a published result. Source: arXiv:2612.09484, Def. 2.3

Every real n x n matrix M in quantum_sync_correlation_matrices_fin n satisfies M.transpose = M.
-/

/-- Every finite-dimensional synchronous quantum correlation moment matrix is symmetric. -/
theorem quantum_sync_correlation_matrices_fin_symmetric (n : ℕ)
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : M ∈ quantum_sync_correlation_matrices_fin n) :
    M.transpose = M := by
  rcases hM with ⟨d, hd, E, hE_proj, hE_tr⟩
  ext i j
  dsimp [Matrix.transpose]
  have h1 : (M j i : ℂ) = quantum_normalized_matrix_trace d (E j * E i) := hE_tr j i
  have h2 : (M i j : ℂ) = quantum_normalized_matrix_trace d (E i * E j) := hE_tr i j
  have htr : quantum_normalized_matrix_trace d (E j * E i) = quantum_normalized_matrix_trace d (E i * E j) := by
    dsimp [quantum_normalized_matrix_trace]
    rw [Matrix.trace_mul_comm]
  have h_eq : (M j i : ℂ) = (M i j : ℂ) := by
    rw [h1, h2, htr]
  exact Complex.ofReal_injective h_eq
