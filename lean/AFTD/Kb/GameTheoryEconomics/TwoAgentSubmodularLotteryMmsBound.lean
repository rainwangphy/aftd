import AFTD.Prelude

/-!
# two_agent_submodular_lottery_mms_bound

Topic: fair_division   Node: e261098a6313

Provenance: formalization of a published result. Source: OP-3523

The upper bound B_κ(α) on expected MMS guarantee is 1 - κ * max(2/3, α)/4 if α ≤ 1 - κ/2, and 1 - κ/4 if α > 1 - κ/2.
-/

/-- The expected MMS threshold function B_κ(α) for two submodular agents at total curvature κ and ex post floor α. -/
noncomputable def two_agent_submodular_lottery_mms_bound (κ α : ℝ) : ℝ := if α ≤ 1 - κ / 2 then 1 - κ * max (2 / 3) α / 4 else 1 - κ / 4
