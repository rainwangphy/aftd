import AFTD.Prelude
import AFTD.Kb.Tcs.Op3688AffineMapOfCoeffs
import AFTD.Kb.Tcs.TwoFourColorCoversWithThreeCommonForceFourthEqual

/-!
# op_3688_affineMap_of_coeffs_apply

Topic: combinatorics   Node: 030978090169

Provenance: helper lemma. step towards op_3688_asymptotic_slicing_ratio_below_four_fifths

The affine map built from coefficients a and constant c evaluates to Σ_i a_i x_i + c.
-/

/-- Evaluation formula for op_3688_affineMap_of_coeffs. -/
theorem op_3688_affineMap_of_coeffs_apply (n : ℕ) (a : Fin n → ℝ) (c : ℝ) (x : Fin n → ℝ) :
    op_3688_affineMap_of_coeffs n a c x = (∑ i : Fin n, a i * x i) + c := by first | exact two_four_color_covers_with_three_common_force_fourth_equal | (apply two_four_color_covers_with_three_common_force_fourth_equal <;> assumption) | (apply two_four_color_covers_with_three_common_force_fourth_equal <;> simp_all) | simpa using two_four_color_covers_with_three_common_force_fourth_equal | (simp only [op_3688_affineMap_of_coeffs] at *; first | exact two_four_color_covers_with_three_common_force_fourth_equal | (apply two_four_color_covers_with_three_common_force_fourth_equal <;> assumption) | (apply two_four_color_covers_with_three_common_force_fourth_equal <;> simp_all) | simpa using two_four_color_covers_with_three_common_force_fourth_equal)
