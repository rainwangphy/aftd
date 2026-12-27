import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone

/-!
# mms_threshold_monotone_lower_asymptotic_threshold_of_exists

Topic: fair_division   Node: 980c28d9f579

Provenance: helper lemma. step towards mms_threshold_monotone_lower_asymptotic

If for all m' ≤ m every monotone instance with n agents and m' goods has an MMS allocation, and the threshold set is bounded above by a counterexample at K goods, then m ≤ μ(n).
-/

/-- Bridge from existence of MMS allocations to the threshold bound m <= μ(n). -/
theorem mms_threshold_monotone_lower_asymptotic_threshold_of_exists (n m : ℕ)
    (hK : ∃ K : ℕ, ¬ mms_exists_monotone n K)
    (hm : ∀ m' ≤ m, mms_exists_monotone n m') :
    m ≤ mms_threshold_monotone n := by
  obtain ⟨K,hK⟩ := hK
  unfold mms_threshold_monotone
  refine le_csSup ⟨K,?_⟩ hm
  intro a ha
  exact le_of_not_ge (fun h => hK (ha K h))
