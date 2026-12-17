import AFTD.Prelude

/-!
# ski_bidding_range_rate

Topic: online_algorithms   Node: 41c1c4bba7e3

Provenance: helper lemma. step towards ski_bidding_count_range_frontier

For reals b and u, the frontier rate profile g_b(u) = (1+u²) / (2 (1 + √(1 + b²(1+u²)))).
-/

/-- The Euler–Lagrange rate profile g_b(u) of the frontier variational problem, with f = 1+u². -/
noncomputable def ski_bidding_range_rate (b u : ℝ) : ℝ := (1 + u^2) / (2 * (1 + Real.sqrt (1 + b^2 * (1 + u^2))))
