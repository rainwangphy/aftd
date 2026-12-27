import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone

/-!
# mms_threshold_monotone_lower_asymptotic_of_sequence

Topic: fair_division   Node: a22d2be359b9

Provenance: helper lemma. step towards mms_threshold_monotone_lower_asymptotic

If a sequence f(n) is eventually at most the MMS threshold μ(n) and deviates from n + log₂ n by o(log₂ n), then max 0 (n + log₂ n - μ(n)) is o(log₂ n).
-/

/-- Analytic reduction of one-sided lower deviation to any bounding sequence f(n). -/
theorem mms_threshold_monotone_lower_asymptotic_of_sequence (f : ℕ → ℝ)
    (hle : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ (mms_threshold_monotone n : ℝ))
    (hdiff : (fun n : ℕ => (n : ℝ) + Real.logb 2 (n : ℝ) - f n) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 (n : ℝ))) :
    (fun n : ℕ => max 0 ((n : ℝ) + Real.logb 2 (n : ℝ) - (mms_threshold_monotone n : ℝ))) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 (n : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [hle, hdiff.bound hε] with n hn he
  refine le_trans ?_ he
  simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_left (0 : ℝ) _)]
  exact max_le (abs_nonneg _) ((sub_le_sub_left hn _).trans (le_abs_self _))
