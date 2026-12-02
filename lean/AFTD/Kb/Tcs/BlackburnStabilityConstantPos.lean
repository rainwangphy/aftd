import AFTD.Prelude

/-!
# blackburn_stability_constant_pos

Topic: information   Node: 874b7667fc72

Provenance: helper lemma. arXiv:2611.28776

For every integer n >= 2, the Blackburn stability constant K_n is strictly positive.
-/

/-- The Blackburn stability constant K_n is strictly positive for every n >= 2. -/
theorem blackburn_stability_constant_pos (n : ℕ) (hn : 2 ≤ n) :
    0 < 2 * Real.sqrt (2 / (n - 1 : ℝ)) * (((n - 1 : ℝ) / n) ^ (((n : ℝ) + 1) / 2)) := by
  have hn2 : (2:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : (0:ℝ) < (n - 1 : ℝ) := by linarith
  have hn0 : (0:ℝ) < (n:ℝ) := by linarith
  have h2 : (0:ℝ) < ((n - 1 : ℝ) / n) := div_pos h1 hn0
  have hsqrt : (0:ℝ) < Real.sqrt (2 / (n - 1 : ℝ)) :=
    Real.sqrt_pos_of_pos (div_pos (by norm_num) h1)
  have hrpow : (0:ℝ) < ((n - 1 : ℝ) / n) ^ (((n : ℝ) + 1) / 2) :=
    Real.rpow_pos_of_pos h2 _
  exact mul_pos (mul_pos (by norm_num) hsqrt) hrpow
