import AFTD.Prelude

/-!
# grid_bernoulli_bound

Topic: information   Node: 0ec51fe433bf

Provenance: helper lemma. arXiv:2612.07561 Theorem 2

For every integer $n \ge 1$, $((5n-1)/(5n))^n \ge 4/5$ by Bernoulli's inequality.
-/

/-- Lower bound ((5n-1)/(5n))^n >= 4/5 from Bernoulli's inequality. -/
theorem grid_bernoulli_bound (n : ℕ) (hn : 1 ≤ n) :
    (4 / 5 : ℝ) ≤ (((5 * n - 1 : ℝ) / (5 * n : ℝ)) ^ n) := by
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h5 : (0:ℝ) < 5 * (n:ℝ) := by linarith
  have ha : (-2:ℝ) ≤ -(1/(5*(n:ℝ))) := by
    have hle : (1:ℝ)/(5*(n:ℝ)) ≤ 2 := by
      rw [div_le_iff₀ h5]
      linarith
    linarith
  have h := one_add_mul_le_pow (a := -(1/(5*(n:ℝ)))) ha n
  have h1 : (1:ℝ) + (n:ℝ) * -(1/(5*(n:ℝ))) = 4/5 := by
    field_simp
    ring
  have h2 : (1:ℝ) + -(1/(5*(n:ℝ))) = (5*(n:ℝ) - 1)/(5*(n:ℝ)) := by
    field_simp
    ring
  rw [h1, h2] at h
  exact h
