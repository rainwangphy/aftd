import AFTD.Prelude
import AFTD.Kb.Tcs.LaurentIsStronglyLogConcave
import AFTD.Kb.Tcs.MulPowLeAddDivTwoPowTwoMul

/-!
# laurent_is_strongly_log_concave_zero

Topic: combinatorics   Node: 6e68be8ce10b

Provenance: helper lemma. arXiv:2612.42426, Section 3

The zero Laurent polynomial is strongly log-concave.
-/

/-- The zero Laurent polynomial is strongly log-concave. -/
lemma laurent_is_strongly_log_concave_zero : laurent_is_strongly_log_concave 0 := by first | exact mul_pow_le_add_div_two_pow_two_mul | (apply mul_pow_le_add_div_two_pow_two_mul <;> assumption) | (apply mul_pow_le_add_div_two_pow_two_mul <;> simp_all) | simpa using mul_pow_le_add_div_two_pow_two_mul | (simp only [laurent_is_strongly_log_concave] at *; first | exact mul_pow_le_add_div_two_pow_two_mul | (apply mul_pow_le_add_div_two_pow_two_mul <;> assumption) | (apply mul_pow_le_add_div_two_pow_two_mul <;> simp_all) | simpa using mul_pow_le_add_div_two_pow_two_mul)
