import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeRequests
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeAttained
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeCeiling

/-!
# half_bundle_three_optimal

Topic: fair_division   Node: 1a538fd9e50a

Provenance: helper lemma. Step for OP-4146 on the sharp conditional half-bundle lottery rate.

For half_bundle_three_requests and cardinality valuations, 6/7 is the greatest real rate for which a half_bundle_lottery exists.
-/

theorem half_bundle_three_optimal :
    IsGreatest {c : ℝ | half_bundle_lottery (fun _ S => (S.card : ℝ)) half_bundle_three_requests c}
      (6/7) := by
  exact ⟨half_bundle_three_attained, fun _ h => half_bundle_three_ceiling h⟩
