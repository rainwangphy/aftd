import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniversalHalfBundleRate
import AFTD.Kb.GameTheoryEconomics.HalfBundleThreeRequests
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# universal_half_bundle_rate_three

Topic: fair_division   Node: e2a5c075000b

Provenance: helper lemma. Step for OP-4146 on the sharp conditional half-bundle lottery rate.

A universal rate c admits a lottery at rate c for half_bundle_three_requests when each agent values every set by its cardinality.
-/

theorem universal_half_bundle_rate_three {c : ℝ} (h : universal_half_bundle_rate c) :
    half_bundle_lottery (fun _ S => (S.card : ℝ)) half_bundle_three_requests c := by
  refine h 3 3 (by decide) (fun _ => 1/3) _ _ (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro i
    refine ⟨by simp, ⟨by simp, fun S T hST => ?_⟩, fun S T => ?_⟩
    · exact Nat.cast_le.mpr (Finset.card_le_card hST)
    · exact_mod_cast Finset.card_union_le S T
  · intro i
    constructor
    · intro S
      unfold half_bundle_three_requests
      split
      · positivity
      · exact Finset.sum_nonneg fun j _ => by split <;> norm_num
    · by_cases hi : i = 2
      · norm_num [half_bundle_three_requests, hi, Finset.sum_add_distrib]
      · simp only [half_bundle_three_requests, hi, if_false]
        rw [Finset.sum_comm]
        norm_num
  · intro i e
    rw [← Finset.sum_filter]
    by_cases hi : i = 2
    · norm_num [half_bundle_three_requests, hi, Finset.sum_add_distrib]
    · simp only [half_bundle_three_requests, hi, if_false]
      rw [Finset.sum_comm]
      simp
