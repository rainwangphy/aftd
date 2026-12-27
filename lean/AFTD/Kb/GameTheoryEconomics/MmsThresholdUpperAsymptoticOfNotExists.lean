import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotoneLtOfNotExists
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotone
import AFTD.Kb.GameTheoryEconomics.MmsThresholdMonotone
import AFTD.Kb.GameTheoryEconomics.MmsExistsMonotoneOfLe

/-!
# mms_threshold_upper_asymptotic_of_not_exists

Topic: fair_division   Node: 122a90cdc8e8

Provenance: helper lemma. step towards mms_threshold_monotone_upper_asymptotic

Assembly: if g(n) − n − log₂ n = o(log₂ n) and for all large n there is no MMS allocation with g(n) goods, then max 0 (μ(n) − n − log₂ n) = o(log₂ n).
-/

theorem mms_threshold_upper_asymptotic_of_not_exists (g : ℕ → ℕ)
    (hg : (fun n : ℕ => (g n : ℝ) - (n : ℝ) - Real.logb 2 (n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => Real.logb 2 (n : ℝ)))
    (hbad : ∀ᶠ n in Filter.atTop, ¬ mms_exists_monotone n (g n)) :
    (fun n : ℕ => max 0 ((mms_threshold_monotone n : ℝ) - (n : ℝ) - Real.logb 2 (n : ℝ)))
      =o[Filter.atTop] (fun n : ℕ => Real.logb 2 (n : ℝ)) := by
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 1,hbad,hg.def hε] with n hn bad he
  have pos : 1 ≤ g n := by
    by_contra h
    exact bad (mms_exists_monotone_of_le n (g n) hn (by omega))
  have b : (mms_threshold_monotone n : ℝ) < g n := by
    exact_mod_cast mms_threshold_monotone_lt_of_not_exists pos bad
  apply le_trans _ he
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) (le_trans (by linarith) (le_abs_self _))
