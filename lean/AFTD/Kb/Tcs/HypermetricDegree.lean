import AFTD.Prelude

/-!
# hypermetric_degree

Topic: combinatorics   Node: e170a6528cf1

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 4, line 2481

Given a natural number n and a function h : Fin n → ℤ, hypermetric_degree h is the real number defined by ((∑ i : Fin n, (h i : ℝ)^2) - 1) / 2.
-/

/-- The normalization exponent d(h) = ((∑ i : Fin n, (h i : ℝ)^2) - 1) / 2 of an integer vector h : Fin n → ℤ as a real number. -/
noncomputable def hypermetric_degree {n : ℕ} (h : Fin n → ℤ) : ℝ := ((∑ i : Fin n, (h i : ℝ) ^ 2) - 1) / 2
