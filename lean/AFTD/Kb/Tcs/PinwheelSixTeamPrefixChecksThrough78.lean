import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixChecksThrough6Rest
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_prefix_checks_through_7_8

Topic: algorithms   Node: cd7098c78c63

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The first 8 of the 50 blocks in the six-team finite certificate pass. This includes all preceding verified branches and the newly checked prefix branches ending at 7, 8.
-/

theorem pinwheel_six_team_prefix_checks_through_7_8 : pinwheel_six_team_completed_prefix_checks 8 := by
  refine ⟨pinwheel_six_team_prefix_checks_through_6_rest, ?_⟩
  change SixTree2742.band 4 [(7,1)] 8 = true
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel
