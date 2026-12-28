import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricOptimalConstant
import AFTD.Kb.Tcs.HypermetricDegree

/-!
# hypermetric_normalized_constant

Topic: combinatorics   Node: ac1cec62b607

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 4, line 2479

Given a natural number n and a function h : Fin n → ℤ, hypermetric_normalized_constant h is the real number defined by (hypermetric_optimal_constant h) ^ (1 / hypermetric_degree h).
-/

/-- The normalized optimal bounding constant F(h) = C(h)^{1/d(h)}. -/
noncomputable def hypermetric_normalized_constant {n : ℕ} (h : Fin n → ℤ) : ℝ := (hypermetric_optimal_constant h) ^ (1 / hypermetric_degree h)
