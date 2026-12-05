import AFTD.Prelude

/-!
# contention_gaussian_moment_gamma

Topic: online_algorithms   Node: 53efd0ba60ab

Provenance: formalization of a published result. Source: arXiv:2612.01408, OP-3052

The real constant gamma is defined as ((3 + sqrt 6) * sqrt (3 - sqrt 6) + (3 - sqrt 6) * sqrt (3 + sqrt 6)) / 12.
-/

/-- The seven-wise Gaussian moment phase ladder constant γ, matching the positive part of 4-node Gauss-Hermite quadrature. -/
noncomputable def contention_gaussian_moment_gamma : ℝ := ((3 + Real.sqrt 6) * Real.sqrt (3 - Real.sqrt 6) + (3 - Real.sqrt 6) * Real.sqrt (3 + Real.sqrt 6)) / 12
