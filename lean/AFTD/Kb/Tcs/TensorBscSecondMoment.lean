import AFTD.Prelude

/-!
# tensor_bsc_second_moment

Topic: information   Node: 47cf4b8713cc

Provenance: formalization of a published result. Source: arXiv:2612.13851

For natural n and bit crossover probability e, the second moment a = E[R^2] of the posterior reliability R = tanh((n - 2K) * log((1 - e)/e) / 2) with K distributed Binomial(n, e).
-/

/-- Second moment of the posterior reliability for an n-fold tensor BSC. -/
noncomputable def tensor_bsc_second_moment (n : ℕ) (e : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (Nat.choose n k : ℝ) * e ^ k * (1 - e) ^ (n - k) *
      (Real.tanh (((n : ℝ) - 2 * (k : ℝ)) * Real.log ((1 - e) / e) / 2)) ^ 2
