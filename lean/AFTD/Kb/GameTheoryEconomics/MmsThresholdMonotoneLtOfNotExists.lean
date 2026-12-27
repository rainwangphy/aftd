import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone

/-!
# mms_threshold_monotone_lt_of_not_exists

Topic: fair_division   Node: d2807f1b5020

Provenance: helper lemma. step towards mms_threshold_monotone_upper_asymptotic

If there is no MMS allocation with K goods, then the threshold μ(n) is strictly below K.
-/

theorem mms_threshold_monotone_lt_of_not_exists {n K : ℕ} (hK : 1 ≤ K)
    (h : ¬ mms_exists_monotone n K) : mms_threshold_monotone n < K := by
  have le : mms_threshold_monotone n ≤ K-1 := by
    apply csSup_le'
    intro m hm
    have : ¬ K ≤ m := fun k => h (hm K k)
    omega
  omega
