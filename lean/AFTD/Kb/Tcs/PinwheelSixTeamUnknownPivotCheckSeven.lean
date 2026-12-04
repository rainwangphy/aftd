import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotPrefixCheck

/-!
# pinwheel_six_team_unknown_pivot_check_seven

Topic: algorithms   Node: 44652a686e62

Provenance: helper lemma. Prospective-pivot proof for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49266, 49271 and 49291.

The prospective-pivot check passes at minimum period seven, including every positive first-team count below seven.
-/

theorem pinwheel_six_team_unknown_pivot_check_seven : pinwheel_six_team_unknown_pivot_prefix_check 7=true := by
  set_option maxRecDepth 18000 in
  set_option maxHeartbeats 32000000 in
  decide +kernel
