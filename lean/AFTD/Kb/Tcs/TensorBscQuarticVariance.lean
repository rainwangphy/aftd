import AFTD.Prelude

/-!
# tensor_bsc_quartic_variance

Topic: information   Node: 0385e98d4351

Provenance: formalization of a published result. Source: arXiv:2612.13851

For natural n and bit crossover probability e, the fourth-order perturbation parameter d = E[R^2 * (1 - R^2)] of the posterior reliability R = tanh((n - 2K) * log((1 - e)/e) / 2) with K distributed Binomial(n, e).
-/

/-- Fourth-order perturbation parameter d = E[R^2(1 - R^2)] for an n-fold tensor BSC. -/
noncomputable def tensor_bsc_quartic_variance (n : ℕ) (e : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    let R := Real.tanh (((n : ℝ) - 2 * (k : ℝ)) * Real.log ((1 - e) / e) / 2)
    (Nat.choose n k : ℝ) * e ^ k * (1 - e) ^ (n - k) * (R ^ 2 * (1 - R ^ 2))
