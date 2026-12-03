import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixChecksThrough4Rest
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_prefix_checks_through_6_7

Topic: algorithms   Node: 1392d8eb6249

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The first 6 of the 50 blocks in the six-team finite certificate pass. This includes all preceding verified branches and the newly checked prefix branches ending at 6, 7.
-/

theorem pinwheel_six_team_prefix_checks_through_6_7 : pinwheel_six_team_completed_prefix_checks 6 := by
  refine ⟨pinwheel_six_team_prefix_checks_through_4_rest, ?_⟩
  change SixTree2742.band 4 [(5,1)] 6 = true ∧
  SixTree2742.band 4 [(5,1)] 7 = true ∧
  SixTree2742.band 4 [(5,1)] 8 = true ∧
  SixTree2742.band 4 [(5,1)] 9 = true ∧
  SixTree2742.band 4 [(5,1)] 10 = true ∧
  SixTree2742.band 4 [(5,1)] 11 = true ∧
  SixTree2742.band 4 [(5,1)] 12 = true ∧
  SixTree2742.band 4 [(5,1)] 13 = true ∧
  SixTree2742.band 4 [(5,1)] 14 = true ∧
  SixTree2742.rootsBeyond 5 = true ∧
  SixTree2742.band 4 [(6,1)] 7 = true
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 16000000 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
