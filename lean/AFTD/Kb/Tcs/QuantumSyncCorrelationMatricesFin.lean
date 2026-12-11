import AFTD.Prelude
import AFTD.Kb.Tcs.QuantumNormalizedMatrixTrace

/-!
# quantum_sync_correlation_matrices_fin

Topic: quantum   Node: 0fe62492643a

Provenance: formalization of a published result. Source: arXiv:2612.09484, Def. 2.3

The set of real n x n matrices M : Matrix (Fin n) (Fin n) ℝ realizable as moment matrices of n orthogonal projections E : Fin n → Matrix (Fin d) (Fin d) ℂ in a finite-dimensional matrix algebra with d ≥ 1, satisfying (M i j : ℂ) = quantum_normalized_matrix_trace d (E i * E j) for all i and j.
-/

/-- The set of real n x n moment matrices realizable by n orthogonal projections in a finite-dimensional matrix algebra M_d(ℂ) under the normalized trace. -/
def quantum_sync_correlation_matrices_fin (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  { M | ∃ (d : ℕ) (_hd : 1 ≤ d) (E : Fin n → Matrix (Fin d) (Fin d) ℂ),
    (∀ k, IsStarProjection (E k)) ∧
    ∀ i j, (M i j : ℂ) = quantum_normalized_matrix_trace d (E i * E j) }
