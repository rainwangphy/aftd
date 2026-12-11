import AFTD.Prelude

/-!
# quantum_normalized_matrix_trace

Topic: quantum   Node: d0cf38ef8860

Provenance: formalization of a published result. Source: arXiv:2612.09484, Sec. 2

The normalized trace of a d x d complex matrix A is (1 / d) * Tr(A), the matrix trace divided by d.
-/

/-- Normalized trace of a d x d complex matrix. -/
noncomputable def quantum_normalized_matrix_trace (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ := Matrix.trace A / (d : ℂ)
