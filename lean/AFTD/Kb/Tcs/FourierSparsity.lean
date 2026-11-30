import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisFourierCoeff

/-!
# fourierSparsity

Topic: circuits   Node: 3902d5c2813f

Provenance: formalization of a published result. Source: arXiv:2611.32163 Definition 13

For a real-valued Boolean function f : (Fin n → Bool) → ℝ, fourierSparsity f is the number of nonzero Fourier-Walsh coefficients of f.
-/

/-- The Fourier sparsity of a real-valued Boolean function f, defined as the number of nonzero Fourier-Walsh coefficients. -/
noncomputable def fourierSparsity {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℕ := Finset.card (Finset.filter (fun S : Finset (Fin n) => BooleanAnalysis.fourierCoeff f S ≠ 0) Finset.univ)
