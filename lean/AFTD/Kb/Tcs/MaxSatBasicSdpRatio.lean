import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.MaxSatIntegralOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimum

/-!
# max_sat_basic_sdp_ratio

Topic: approximation   Node: ea55f2324e39

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, definition of α_K. Only positive denominators are included so that the real ratio is defined.

For a set of allowed clause lengths K : Set ℕ, max_sat_basic_sdp_ratio K is the real infimum (sInf) of all r : ℝ such that there exist n : ℕ and F : List (WeightedSatClause n) satisfying (i) C.lits.length ∈ K for every C ∈ F, (ii) 0 < max_sat_basic_sdp_optimum F and (iii) r = max_sat_integral_optimum F / max_sat_basic_sdp_optimum F. Each optimum is computed from F. Instances with zero SDP optimum are excluded.
-/

noncomputable def max_sat_basic_sdp_ratio (K : Set ℕ) : ℝ :=
  sInf {r : ℝ | ∃ (n : ℕ) (F : List (WeightedSatClause n)),
    (∀ C ∈ F, C.lits.length ∈ K) ∧ 0 < max_sat_basic_sdp_optimum F ∧
    r = max_sat_integral_optimum F / max_sat_basic_sdp_optimum F}
