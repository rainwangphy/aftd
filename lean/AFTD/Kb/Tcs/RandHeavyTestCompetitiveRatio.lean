import AFTD.Prelude
import AFTD.Kb.Tcs.RandHeavyTestIsCompetitive

/-!
# rand_heavy_test_competitive_ratio

Topic: online_algorithms   Node: 85bb1b5b178f

Provenance: formalization of a published result. Source: arXiv:2612.41539, A tighter analysis of randomized cycle exploration, Section 1

The competitive ratio `rand_heavy_test_competitive_ratio α` of RandHeavyTest_α over all weighted cycles is the infimum `sInf { ρ : ℝ | rand_heavy_test_is_competitive α ρ }` of all competitive ratios ρ.
-/

/-- The competitive ratio of RandHeavyTest_α over all weighted cycles. -/
noncomputable def rand_heavy_test_competitive_ratio (α : ℝ) : ℝ :=
  sInf { ρ : ℝ | rand_heavy_test_is_competitive α ρ }
