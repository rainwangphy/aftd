import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatInstance

/-!
# max_sat_instance_example

Topic: approximation   Node: 966fcecb7cc3

Provenance: helper lemma. arXiv:2611.38240, Section 2

There exists a valid MAX SAT instance `I : MaxSatInstance` with `I.clauseLengths = {1}`, `I.opt = 1`, and `I.sdp = 1`.
-/

/-- Witness that valid MAX SAT instances exist. -/
theorem max_sat_instance_example :
    ∃ I : MaxSatInstance, I.clauseLengths = {1} ∧ I.opt = 1 ∧ I.sdp = 1 := ⟨⟨{1}, 1, 1, by norm_num, by norm_num, le_rfl⟩, rfl, rfl, rfl⟩
