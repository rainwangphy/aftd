import AFTD.Prelude

/-!
# ski_bidding_count_primitive

Topic: online_algorithms   Node: a930c77bf6c5

Provenance: helper lemma. step towards ski_bidding_count_range_frontier

For reals b and u, the primitive F_b(u) = 4 arctan u + 4u/(1+u²) + 4u√(1+b²(1+u²))/(1+u²) + 4 arcsin(u/√((1+u²)(1+b²))).
-/

/-- Antiderivative of 1/(g_b (f/2 − g_b)), the count-budget integrand up to the log 2 factor. -/
noncomputable def ski_bidding_count_primitive (b u : ℝ) : ℝ := 4 * Real.arctan u + 4 * u / (1 + u^2) +
      4 * u * Real.sqrt (1 + b^2 * (1 + u^2)) / (1 + u^2) +
      4 * Real.arcsin (u / Real.sqrt ((1 + u^2) * (1 + b^2)))
