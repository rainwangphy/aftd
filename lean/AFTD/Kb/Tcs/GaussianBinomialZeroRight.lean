import AFTD.Prelude
import AFTD.Kb.Tcs.GaussianBinomial

/-!
# gaussian_binomial_zero_right

Topic: combinatorics   Node: a2cdf1fb5044

Provenance: formalization of a published result. Source: arXiv:2612.01900 Section 2

For every natural number m, the Gaussian binomial coefficient [m choose 0]_q is 1.
-/

/-- The Gaussian binomial coefficient [m choose 0]_q equals 1. -/
theorem gaussian_binomial_zero_right (m : ℕ) : gaussian_binomial m 0 = 1 := by
  cases m <;> rfl
