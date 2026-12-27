import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone
import AFTD.Kb.GameTheoryEconomics.AsymptoticsIsLittleOOfPosNeg
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneUpperAsymptotic
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLowerAsymptotic

/-!
# mms_threshold_monotone_asymptotic

Topic: fair_division   Node: f3e4d07ca8b3

Provenance: original. Related work: open question of arXiv:2610.06125 (On MMS allocations with few items), Sec. 3; the paper proves n + 0.93 log₂ n ≤ μ(n) ≤ n + log₂ n + O(log log n) for large n (Theorem 1, Theorem 6, Lemmas 8 and 9)

Open problem (arXiv:2610.06125, Sec. 3): for monotone valuations over goods, μ(n) = n + log₂ n + o(log₂ n) as n → ∞; i.e. (μ(n) − n − log₂ n) / log₂ n → 0.
-/

theorem mms_threshold_monotone_asymptotic :
    (fun n : ℕ => (mms_threshold_monotone n : ℝ) - n - Real.logb 2 n) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 n) := by
  refine asymptotics_isLittleO_of_pos_neg _ _ mms_threshold_monotone_upper_asymptotic ?_
  refine mms_threshold_monotone_lower_asymptotic.congr_left ?_
  intro n
  congr 1
  ring
