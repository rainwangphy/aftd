import AFTD.Prelude

/-!
# bomb_quarter_power_constant

Topic: online_algorithms   Node: 43b20464d9b1

Provenance: original. Related work: knowledgebase, OP-3083

The asymptotic quarter-power scaling constant for random decision order greedy matching on the bomb graph, defined as a real number in ℝ equal to 2 * Real.Gamma (5 / 4) / (3 * Real.sqrt Real.pi).
-/

/-- The limiting quarter-power correction constant 2 * Gamma(5/4) / (3 * sqrt(pi)) for random-decision-order greedy matching on the bomb graph. -/
noncomputable def bomb_quarter_power_constant : ℝ := (2 * Real.Gamma (5 / 4)) / (3 * Real.sqrt Real.pi)
