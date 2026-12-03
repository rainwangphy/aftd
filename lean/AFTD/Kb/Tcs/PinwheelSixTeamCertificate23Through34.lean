import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_certificate_2_3_through_3_4

Topic: algorithms   Node: d7d0f904540c

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The six-team finite certificate accepts the specified prefix branches with first periods from 2 through 3. The branches use exact natural-number arithmetic and the seven verified calendars.
-/

theorem pinwheel_six_team_certificate_2_3_through_3_4 :
  SixTree2742.band 4 [(2,1)] 3 = true ∧
  SixTree2742.band 4 [(2,1)] 4 = true ∧
  SixTree2742.rootsBeyond 2 = true ∧
  SixTree2742.band 4 [(3,1)] 4 = true := by
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 16000000 in
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
