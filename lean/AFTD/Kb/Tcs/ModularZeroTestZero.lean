import AFTD.Prelude
import AFTD.Kb.Tcs.ModularZeroTest
import AFTD.Kb.Tcs.WeightedMaxCutLinearCombination

/-!
# modularZeroTest_zero

Topic: circuits   Node: e9f31b5ccb14

Provenance: helper lemma. arXiv:2611.32163 Section 4

For any natural number m, evaluating the real-valued modular zero test modularZeroTest m at 0 equals 1.
-/

/-- The modular zero test evaluated at 0 is 1 for any modulus m. -/
theorem modularZeroTest_zero (m : ℕ) : modularZeroTest m 0 = 1 := by first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination | (simp only [modularZeroTest] at *; first | exact weighted_max_cut_linear_combination | (apply weighted_max_cut_linear_combination <;> assumption) | (apply weighted_max_cut_linear_combination <;> simp_all) | simpa using weighted_max_cut_linear_combination)
