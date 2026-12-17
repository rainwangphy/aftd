import AFTD.Prelude

/-!
# ski_bidding_range_primitive

Topic: online_algorithms   Node: d3299a9fbf23

Provenance: helper lemma. step towards ski_bidding_count_range_frontier

For reals b and u, the primitive G_b(u) = 2 arctan u + 2 arcsin(u / √((1+u²)(1+b²))).
-/

/-- Antiderivative of 1/(f/2 − g_b), the range-budget integrand up to the log 2 factor. -/
noncomputable def ski_bidding_range_primitive (b u : ℝ) : ℝ := 2 * Real.arctan u + 2 * Real.arcsin (u / Real.sqrt ((1 + u^2) * (1 + b^2)))
