import AFTD.Prelude
import AFTD.Kb.Tcs.FischerInner
import AFTD.Kb.Tcs.MordellTenIntegerNormSum

/-!
# fischer_inner_zero_left

Topic: combinatorics   Node: f94a02f1f0e2

Provenance: helper lemma. arXiv:2612.27459 Section 2.1

The Fischer inner product of 0 with any polynomial g is 0.
-/

/-- The Fischer inner product of the zero polynomial with any polynomial is zero. -/
lemma fischer_inner_zero_left {d : ℕ} (g : MvPolynomial (Fin d) ℂ) : fischer_inner 0 g = 0 := by first | exact mordell_ten_integer_norm_sum | (apply mordell_ten_integer_norm_sum <;> assumption) | (apply mordell_ten_integer_norm_sum <;> simp_all) | simpa using mordell_ten_integer_norm_sum | (simp only [fischer_inner] at *; first | exact mordell_ten_integer_norm_sum | (apply mordell_ten_integer_norm_sum <;> assumption) | (apply mordell_ten_integer_norm_sum <;> simp_all) | simpa using mordell_ten_integer_norm_sum)
