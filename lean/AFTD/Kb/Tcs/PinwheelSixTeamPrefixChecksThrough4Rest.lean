import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixChecksThroughFirstFourBlocks
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_prefix_checks_through_4_rest

Topic: algorithms   Node: b08aa139a67e

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The first 5 of the 50 blocks in the six-team finite certificate pass. This includes all preceding verified branches and the newly checked prefix branches ending at 4, rest.
-/

theorem pinwheel_six_team_prefix_checks_through_4_rest : pinwheel_six_team_completed_prefix_checks 5 := by
  refine ⟨pinwheel_six_team_prefix_checks_through_first_four_blocks, ?_⟩
  change SixTree2742.band 4 [(4,1)] 7 = true ∧
  SixTree2742.band 4 [(4,1)] 8 = true ∧
  SixTree2742.band 4 [(4,1)] 9 = true ∧
  SixTree2742.band 4 [(4,1)] 10 = true ∧
  SixTree2742.band 4 [(4,1)] 11 = true ∧
  SixTree2742.rootsBeyond 4 = true
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 16000000 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
