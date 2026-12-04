import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotPrefixCheck
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotCheckSeven

/-!
# pinwheel_six_team_unknown_pivot_checks_seven_through_nine

Topic: algorithms   Node: a29e9d57913a

Provenance: helper lemma. Prospective-pivot proof for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49266, 49271 and 49291.

All prospective-pivot checks pass at minimum periods seven, eight and nine.
-/

theorem pinwheel_six_team_unknown_pivot_checks_seven_through_nine : ∀ z : ℕ, 7 ≤ z → z < 10 → pinwheel_six_team_unknown_pivot_prefix_check z=true := by
  intro z lo hi
  interval_cases z
  · exact pinwheel_six_team_unknown_pivot_check_seven
  · set_option maxRecDepth 18000 in
    set_option maxHeartbeats 32000000 in
    decide +kernel
  · set_option maxRecDepth 18000 in
    set_option maxHeartbeats 32000000 in
    decide +kernel
