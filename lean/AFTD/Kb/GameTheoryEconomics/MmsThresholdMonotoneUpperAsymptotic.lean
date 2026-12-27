import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsBadCover
import AFTD.Kb.GameTheoryEconomics.MmsBlockCountValuation
import AFTD.Kb.GameTheoryEconomics.MmsBadCoverNotExists
import AFTD.Kb.GameTheoryEconomics.MmsHasBadCover
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLtOfNotExists
import AFTD.Kb.GameTheoryEconomics.MmsThresholdUpperAsymptoticOfNotExists
import AFTD.Kb.GameTheoryEconomics.MmsBadCoverAsymptotic
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone

/-!
# mms_threshold_monotone_upper_asymptotic

Topic: fair_division   Node: 0d5752171646

Provenance: helper lemma. step towards mms_threshold_monotone_asymptotic

Asymptotic upper bound on μ(n) from arXiv:2610.06125 (Section 3): the threshold μ(n) is at most n + log₂ n + o(log₂ n) as n → ∞.
-/

/-- The threshold μ(n) for MMS existence under monotone valuations satisfies μ(n) ≤ n + log₂ n + o(log₂ n) as n → ∞. -/
theorem mms_threshold_monotone_upper_asymptotic :
    (fun n : ℕ => max 0 ((mms_threshold_monotone n : ℝ) - (n : ℝ) - Real.logb 2 (n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 (n : ℝ)) := by
  obtain ⟨g,hg,hbad⟩ := mms_bad_cover_asymptotic
  apply mms_threshold_upper_asymptotic_of_not_exists g hg
  filter_upwards [Filter.eventually_ge_atTop 1,hbad] with n hn h
  obtain ⟨P,hP⟩ := h
  exact mms_bad_cover_not_exists hn hP
