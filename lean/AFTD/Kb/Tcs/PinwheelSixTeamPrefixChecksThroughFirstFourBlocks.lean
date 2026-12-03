import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamCompletedPrefixChecks
import AFTD.Kb.Tcs.PinwheelSixTeamCertificate23Through34
import AFTD.Kb.Tcs.PinwheelSixTeamCertificate35Through3Rest
import AFTD.Kb.Tcs.PinwheelSixTeamCertificate45Through45
import AFTD.Kb.Tcs.PinwheelSixTeamCertificate46Through46

/-!
# pinwheel_six_team_prefix_checks_through_first_four_blocks

Topic: algorithms   Node: 7c17c74d5d6a

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

The first four blocks of the six-team numerical certificate pass, through the branch with first period four, team size one and next period six.
-/

theorem pinwheel_six_team_prefix_checks_through_first_four_blocks : pinwheel_six_team_completed_prefix_checks 4 := by
  exact ⟨⟨⟨⟨trivial, pinwheel_six_team_certificate_2_3_through_3_4⟩, pinwheel_six_team_certificate_3_5_through_3_rest⟩, pinwheel_six_team_certificate_4_5_through_4_5⟩, pinwheel_six_team_certificate_4_6_through_4_6⟩
