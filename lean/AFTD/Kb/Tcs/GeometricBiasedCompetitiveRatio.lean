import AFTD.Prelude

/-!
# geometricBiasedCompetitiveRatio

Topic: online_algorithms   Node: f77ec47d653d

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 5

For p : ℝ, geometricBiasedCompetitiveRatio p is the infimum sInf of the set { 1 + (r ^ 2 + r * Real.sqrt ((1 - 2 * p) ^ 2 * r ^ 2 + 4 * p * (1 - p))) / (r - 1) | r > 1 }.
-/

/-- The geometric recurrence bound for linear search with a biased coin with parameter p. -/
noncomputable def geometricBiasedCompetitiveRatio (p : ℝ) : ℝ := sInf { 1 + (r ^ 2 + r * Real.sqrt ((1 - 2 * p) ^ 2 * r ^ 2 + 4 * p * (1 - p))) / (r - 1) | r > 1 }
