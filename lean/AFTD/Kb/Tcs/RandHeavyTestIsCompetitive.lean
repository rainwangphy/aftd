import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestCycleCost
import AFTD.Kb.Tcs.CycleOfflineOpt

/-!
# rand_heavy_test_is_competitive

Topic: online_algorithms   Node: 43e8bbccd73a

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Section 1

A real number ρ is a competitive ratio for RandHeavyTest_α, denoted `rand_heavy_test_is_competitive α ρ`, if for every list `edges : List ℝ` of at least 3 strictly positive edge weights, `rand_heavy_test_cycle_cost α edges h_len ≤ ρ * cycle_offline_opt edges`.
-/

/-- Predicate that RandHeavyTest_α achieves competitive ratio ρ on all weighted cycles. -/
def rand_heavy_test_is_competitive (α ρ : ℝ) : Prop :=
  ∀ (edges : List ℝ) (h_len : 3 ≤ edges.length) (_h_pos : ∀ e ∈ edges, 0 < e),
    rand_heavy_test_cycle_cost α edges h_len ≤ ρ * cycle_offline_opt edges
