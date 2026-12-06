import AFTD.Prelude

/-!
# hermitian_trace_norm

Topic: quantum   Node: 6dbc5c887c3a

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (171)

The trace norm ||A||_1 of a Hermitian matrix A on a d-dimensional complex space, equal to the sum of the absolute values of its eigenvalues.
-/

open scoped BigOperators in
/-- The trace norm of a Hermitian matrix as the sum of absolute values of its eigenvalues. -/
noncomputable def hermitian_trace_norm (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.IsHermitian) : ℝ := ∑ k : Fin d, |hA.eigenvalues k|
