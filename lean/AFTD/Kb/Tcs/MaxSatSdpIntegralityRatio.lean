import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatInstance

/-!
# max_sat_sdp_integrality_ratio

Topic: approximation   Node: 47a9f695098a

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2

For any set of clause lengths `K : Set ℕ`, the integrality ratio `max_sat_sdp_integrality_ratio K` is the infimum in `ℝ` (`sInf`) of `I.opt / I.sdp` over all instances `I : MaxSatInstance` such that `I.clauseLengths ⊆ K`.
-/

/-- Integrality ratio α_K of the basic SDP relaxation for MAX K-SAT. -/
noncomputable def max_sat_sdp_integrality_ratio (K : Set ℕ) : ℝ := sInf { I.opt / I.sdp | (I : MaxSatInstance) (_ : I.clauseLengths ⊆ K) }
