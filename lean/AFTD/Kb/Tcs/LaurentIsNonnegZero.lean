import AFTD.Prelude
import AFTD.Kb.Tcs.LaurentIsNonneg
import AFTD.Kb.Tcs.MulPowLeAddDivTwoPowTwoMul

/-!
# laurent_is_nonneg_zero

Topic: combinatorics   Node: 7dc9984c4ce0

Provenance: helper lemma. folklore

The zero Laurent polynomial has nonnegative coefficients.
-/

/-- The zero Laurent polynomial is nonnegative. -/
lemma laurent_is_nonneg_zero : laurent_is_nonneg 0 := by first | exact mul_pow_le_add_div_two_pow_two_mul | (apply mul_pow_le_add_div_two_pow_two_mul <;> assumption) | (apply mul_pow_le_add_div_two_pow_two_mul <;> simp_all) | simpa using mul_pow_le_add_div_two_pow_two_mul | (simp only [laurent_is_nonneg] at *; first | exact mul_pow_le_add_div_two_pow_two_mul | (apply mul_pow_le_add_div_two_pow_two_mul <;> assumption) | (apply mul_pow_le_add_div_two_pow_two_mul <;> simp_all) | simpa using mul_pow_le_add_div_two_pow_two_mul)
