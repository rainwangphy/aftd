import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.MaxSatBasicSdpValue

/-!
# max_sat_basic_sdp_optimum

Topic: approximation   Node: 94a9d2471e3b

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, Figure 1 and definition of SDP(I), using a supremum.

With n : ℕ implicit, the basic SDP optimum of F : List (WeightedSatClause n) is the real supremum (sSup) of the range of the function sending each D : max_sat_basic_sdp_solution F to max_sat_basic_sdp_value D.
-/

noncomputable def max_sat_basic_sdp_optimum {n : ℕ} (F : List (WeightedSatClause n)) : ℝ :=
  sSup (Set.range (fun D : max_sat_basic_sdp_solution F => max_sat_basic_sdp_value D))
