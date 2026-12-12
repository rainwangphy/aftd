import AFTD.Prelude

/-!
# hilbert_norm

Topic: quantum   Node: 73b123fc6211

Provenance: formalization of a published result. Source: arXiv:2612.01489, Sec. 6

The Hilbert space norm of a complex vector indexed by a finite type is the square root of the sum of squared magnitudes of its components.
-/

/-- Euclidean norm on a finite-dimensional complex vector space. -/
noncomputable def hilbert_norm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, Complex.normSq (v i))
