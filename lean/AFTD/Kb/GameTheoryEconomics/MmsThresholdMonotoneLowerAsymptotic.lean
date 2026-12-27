import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLowerAsymptoticOfSequence
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLowerAsymptoticThresholdOfExists
import AFTD.Kb.GameTheoryEconomics.MmsNotExistsMonotoneEventually
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLowerAsymptoticSequenceExists
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone

/-!
# mms_threshold_monotone_lower_asymptotic

Topic: fair_division   Node: 0e3f095cd066

Provenance: helper lemma. step towards mms_threshold_monotone_asymptotic

Conjectured asymptotic lower bound on μ(n) (OP-87, arXiv:2610.06125, Section 3): the threshold μ(n) is at least n + log₂ n - o(log₂ n) as n → ∞.
-/

/-- The threshold μ(n) for MMS existence under monotone valuations satisfies μ(n) ≥ n + log₂ n - o(log₂ n) as n → ∞. -/
theorem mms_threshold_monotone_lower_asymptotic :
    (fun n : ℕ => max 0 ((n : ℝ) + Real.logb 2 (n : ℝ) - (mms_threshold_monotone n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 (n : ℝ)) := by
  obtain ⟨f,hf,he⟩ := mms_threshold_monotone_lower_asymptotic_sequence_exists
  refine mms_threshold_monotone_lower_asymptotic_of_sequence (fun n => ↑(f n)) ?_ he
  filter_upwards [hf, mms_not_exists_monotone_eventually] with n hn hK
  exact_mod_cast mms_threshold_monotone_lower_asymptotic_threshold_of_exists n (f n) hK hn
