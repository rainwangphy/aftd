import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatBasicSdpRatio
import AFTD.Kb.Tcs.MaxSatBasicSdpRatioLtIff
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimumBounds
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimum
import AFTD.Kb.Tcs.WeightedSatFormulaWeight
import AFTD.Kb.Tcs.MaxSatIntegralOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpValue
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# max_sat_basic_sdp_four_le_one_four

Topic: approximation   Node: 9b59f5993314

Provenance: helper lemma. For OP-2621 on the basic SDP ratio, arXiv:2611.38240, Section 2, Figure 1.

The basic SDP integrality ratio for clause lengths in {1, 2, 3, 4} is at most that for clause lengths in {1, 4}.
-/

theorem max_sat_basic_sdp_four_le_one_four :
    max_sat_basic_sdp_ratio {1, 2, 3, 4} ≤ max_sat_basic_sdp_ratio {1, 4} := by
  classical
  have sub : ({1, 4} : Set ℕ) ⊆ {1, 2, 3, 4} := by
    intro i hi
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
    tauto
  have nn (K : Set ℕ) : 0 ≤ max_sat_basic_sdp_ratio K := by
    apply Real.sInf_nonneg
    rintro _ ⟨n, F, _, h, rfl⟩
    exact div_nonneg (max_sat_basic_sdp_optimum_bounds F).1 h.le
  by_contra! h
  have ht := lt_of_le_of_lt (nn _) h
  obtain ⟨n, F, hF, D, hd⟩ :=
    (max_sat_basic_sdp_ratio_lt_iff {1,4} (by simp) ht).mp h
  exact lt_irrefl _ ((max_sat_basic_sdp_ratio_lt_iff {1,2,3,4} (by simp) ht).mpr
    ⟨n, F, fun C hC => sub (hF C hC), D, hd⟩)
