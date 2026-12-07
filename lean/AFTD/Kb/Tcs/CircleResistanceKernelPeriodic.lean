import AFTD.Prelude
import AFTD.Kb.Tcs.CircleResistanceKernel
import AFTD.Kb.Tcs.WeightedMaxCutLinearCombination

/-!
# circle_resistance_kernel_periodic

Topic: graphs   Node: 29b1afc25245

Provenance: helper lemma. OP-3097

For any real number t, the circle resistance kernel evaluated at t + 1 equals its value at t.
-/

/-- The unit-circle resistance kernel is periodic with period 1. -/
theorem circle_resistance_kernel_periodic (t : ℝ) : circle_resistance_kernel (t + 1) = circle_resistance_kernel t := by first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination | (simp only [circle_resistance_kernel] at *; first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination)
