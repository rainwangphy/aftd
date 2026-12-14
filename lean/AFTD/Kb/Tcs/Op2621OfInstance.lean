import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatSdpIntegralityRatioLeOfInstance
import AFTD.Kb.Tcs.MaxSatSdpIntegralityRatio
import AFTD.Kb.Tcs.MaxSatInstance

/-!
# op2621_of_instance

Topic: approximation   Node: 0ed46ccc30fd

Provenance: helper lemma. arXiv:2611.38240, Sec. 7

If there exists a MAX 4-SAT instance I with clause lengths in {1, 2, 3, 4} such that I.opt / I.sdp < 7/8, then the basic SDP integrality ratio of MAX 4-SAT is strictly below 7/8.
-/

/-- A single MAX 4-SAT instance with ratio below 7/8 implies the SDP integrality ratio is strictly below 7/8. -/
theorem op2621_of_instance (I : MaxSatInstance) (hI : I.clauseLengths ⊆ {1, 2, 3, 4})
    (h : I.opt / I.sdp < 7 / 8) :
    max_sat_sdp_integrality_ratio {1, 2, 3, 4} < 7 / 8 :=
  lt_of_le_of_lt (max_sat_sdp_integrality_ratio_le_of_instance {1, 2, 3, 4} I hI) h
