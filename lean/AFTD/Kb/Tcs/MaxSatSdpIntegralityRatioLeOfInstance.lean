import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatInstance
import AFTD.Kb.Tcs.MaxSatSdpIntegralityRatio

/-!
# max_sat_sdp_integrality_ratio_le_of_instance

Topic: approximation   Node: 758aaec57291

Provenance: helper lemma. arXiv:2611.38240, Section 2

For any set of clause lengths `K : Set ℕ` and any MAX SAT instance `I : MaxSatInstance` satisfying `I.clauseLengths ⊆ K`, the integrality ratio satisfies `max_sat_sdp_integrality_ratio K ≤ I.opt / I.sdp`.
-/

/-- The integrality ratio is bounded by the ratio of any single instance with clause lengths in K. -/
theorem max_sat_sdp_integrality_ratio_le_of_instance (K : Set ℕ) (I : MaxSatInstance)
    (hI : I.clauseLengths ⊆ K) :
    max_sat_sdp_integrality_ratio K ≤ I.opt / I.sdp := by
  unfold max_sat_sdp_integrality_ratio
  apply csInf_le
  · use 0
    rintro x ⟨I', hI', rfl⟩
    exact div_nonneg I'.opt_nonneg (le_of_lt I'.sdp_pos)
  · exact ⟨I, hI, rfl⟩
