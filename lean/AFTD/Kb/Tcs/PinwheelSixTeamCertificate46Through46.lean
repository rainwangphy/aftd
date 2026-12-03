import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck

/-!
# pinwheel_six_team_certificate_4_6_through_4_6

Topic: algorithms   Node: e261e0b62c25

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The six-team finite certificate accepts the specified prefix branches with first periods from 4 through 4. The branches use exact natural-number arithmetic and the seven verified calendars.
-/

theorem pinwheel_six_team_certificate_4_6_through_4_6 :
  SixTree2742.band 4 [(4,1)] 6 = true := by
  set_option maxRecDepth 16000 in
  set_option maxHeartbeats 16000000 in
  decide +kernel
