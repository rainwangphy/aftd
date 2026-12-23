import AFTD.Prelude

/-!
# binomial_occupancy_mean

Topic: combinatorics   Node: 0524cfc8d342

Provenance: formalization of a published result. Source: arXiv:2612.33544

The rational number defined for natural numbers n, m, and j by: if j ≤ m, then n * (m.choose j) * (1 / n)^j * (1 - 1 / n)^(m - j) evaluated in ℚ, and 0 otherwise.
-/

/-- Expected number of bins with occupancy j under m independent uniform balls into n bins in ℚ. -/
def binomial_occupancy_mean (n m j : ℕ) : ℚ :=
  if j ≤ m then
    (n : ℚ) * (m.choose j : ℚ) * (1 / (n : ℚ)) ^ j * (1 - 1 / (n : ℚ)) ^ (m - j)
  else 0
