import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.WeightedSatFormulaWeight
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.MaxSatBasicSdpValue
import AFTD.Kb.Tcs.MaxSatIntegralOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpOptimum
import AFTD.Kb.Tcs.MaxSatBasicSdpOfAssignment
import AFTD.Kb.Tcs.MaxSatBasicSdpValueLeTwiceOptimum

/-!
# max_sat_basic_sdp_optimum_bounds

Topic: approximation   Node: a4e1173f816b

Provenance: helper lemma. For OP-2621 on the basic SDP ratio, arXiv:2611.38240, Section 2, Figure 1.

For every weighted formula F, the integral optimum is nonnegative and is at most the basic SDP optimum, which in turn is at most twice the integral optimum.
-/

theorem max_sat_basic_sdp_optimum_bounds {n : ℕ} (F : List (WeightedSatClause n)) :
    0 ≤ max_sat_integral_optimum F ∧
    max_sat_integral_optimum F ≤ max_sat_basic_sdp_optimum F ∧
    max_sat_basic_sdp_optimum F ≤ 2 * max_sat_integral_optimum F := by
  have b : BddAbove (Set.range (fun D : max_sat_basic_sdp_solution F => max_sat_basic_sdp_value D)) := by
    refine ⟨2 * max_sat_integral_optimum F, ?_⟩
    rintro _ ⟨D, rfl⟩
    exact max_sat_basic_sdp_value_le_twice_optimum D
  obtain ⟨D, _⟩ := max_sat_basic_sdp_of_assignment F (fun _ => false)
  have h : max_sat_integral_optimum F ≤ max_sat_basic_sdp_optimum F := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨σ, rfl⟩
    obtain ⟨D', e⟩ := max_sat_basic_sdp_of_assignment F σ
    exact le_csSup b ⟨D', e⟩
  have u : max_sat_basic_sdp_optimum F ≤ 2 * max_sat_integral_optimum F := by
    unfold max_sat_basic_sdp_optimum
    refine csSup_le ⟨_, D, rfl⟩ ?_
    rintro _ ⟨D', rfl⟩
    exact max_sat_basic_sdp_value_le_twice_optimum D'
  exact ⟨by linarith, h, u⟩
