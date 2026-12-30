import AFTD.Prelude

/-!
# prophet_telescoping_term_factorization

Topic: online_algorithms   Node: 0553480cbb9d

Provenance: helper lemma. arXiv:2612.41760 Lemma 2.2

For real numbers x_{j-1} > x_j > x_{j+1} > 0 and 1 ≤ j < n, the term T_j = (x_j - x_{j+1})^n / (x_{j-1} - x_j)^{n-1} factors as (x_j^n / x_{j-1}^{n-1}) * ((1 - r_{j+1})^n / (1 - r_j)^{n-1}), where r_{j+1} = x_{j+1} / x_j and r_j = x_j / x_{j-1}.
-/

/-- Factorization of T_j into ratio of powers of x and powers of (1 - r). -/
theorem prophet_telescoping_term_factorization (n : ℕ) (x : ℕ → ℝ) (j : ℕ)
    (hj1 : 1 ≤ j) (hjn : j < n)
    (hx_dec0 : x j < x (j - 1)) (hx_dec1 : x (j + 1) < x j) (hx_pos : 0 < x (j + 1)) :
    let T : ℝ := (x j - x (j + 1)) ^ n / (x (j - 1) - x j) ^ (n - 1)
    let r_prev : ℝ := x j / x (j - 1)
    let r_next : ℝ := x (j + 1) / x j
    T = (x j ^ n / x (j - 1) ^ (n - 1)) * ((1 - r_next) ^ n / (1 - r_prev) ^ (n - 1)) := by
  intro T r_prev r_next
  have _ := hj1
  have _ := hjn
  have hxj_pos : 0 < x j := lt_trans hx_pos hx_dec1
  have hxjm1_pos : 0 < x (j - 1) := lt_trans hxj_pos hx_dec0
  have hxj_ne : x j ≠ 0 := ne_of_gt hxj_pos
  have hxjm1_ne : x (j - 1) ≠ 0 := ne_of_gt hxjm1_pos
  have hnum : x j - x (j + 1) = x j * (1 - r_next) := by
    dsimp [r_next]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hxj_ne]
  have hden : x (j - 1) - x j = x (j - 1) * (1 - r_prev) := by
    dsimp [r_prev]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hxjm1_ne]
  dsimp [T]
  rw [hnum, hden, mul_pow, mul_pow]
  exact mul_div_mul_comm (x j ^ n) ((1 - r_next) ^ n) (x (j - 1) ^ (n - 1)) ((1 - r_prev) ^ (n - 1))
