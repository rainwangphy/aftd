import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRateThree
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeCeiling

/-!
# universal_half_bundle_rate_le_six_sevenths

Topic: fair_division   Node: c7d96cfa22e8

Provenance: helper lemma. Step for OP-4146 on the sharp conditional half-bundle lottery rate.

Every real c satisfying universal_half_bundle_rate is at most 6/7.
-/

theorem universal_half_bundle_rate_le_six_sevenths {c : ℝ} (h : universal_half_bundle_rate c) :
    c ≤ 6/7 := by
  exact half_bundle_three_ceiling (universal_half_bundle_rate_three h)
