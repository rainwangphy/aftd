import AFTD.Prelude
import AFTD.Kb.Tcs.ShortStarScalarLowerBound

/-!
# short_star_scalar_strict_base

Topic: combinatorics   Node: ace2d8286491

Provenance: helper lemma. Strict capacity gap for arXiv:2612.00371v1, Conjecture 8.2.

For every positive real z, the short-star scalar capacity expression is strictly greater than log(1-exp(-1)).
-/

theorem short_star_scalar_strict_base (z : ℝ) (hz : 0 < z) :
    Real.log (1 - Real.exp (-1)) < z^2 + z^3 - 2 - 2*Real.log z := by
  have hp : 0 < 1 - Real.exp (-1) := by linarith [Real.exp_neg_one_lt_half]
  have hq : 1 - Real.exp (-1) < (633:ℝ)/1000 := by linarith [Real.exp_neg_one_gt_d9]
  have hl := Real.log_lt_log hp hq
  linarith [short_star_scalar_lower_bound z hz]
