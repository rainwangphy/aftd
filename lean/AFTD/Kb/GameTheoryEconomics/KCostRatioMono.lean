import AFTD.Prelude

/-!
# k_cost_ratio_mono

Topic: mechanism_design   Node: 03ab439ceb52

Provenance: helper lemma. arXiv:2612.03036 Appendix A

The sequence (1 - 1/n)^n is nondecreasing in n for n ≥ 1.
-/

lemma k_cost_ratio_mono_step (n : ℕ) (hn : 2 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1) := by
  set x : ℝ := (n : ℝ)
  have hx : (2 : ℝ) ≤ x := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx1 : 0 < x := by linarith
  have hx2 : 0 < x + 1 := by linarith
  have hx3 : 0 < x - 1 := by linarith
  have hx4 : 0 < x ^ 2 - 1 := by nlinarith

  have h_alg1 : 1 - 1 / x = (x - 1) / x := by
    have : x ≠ 0 := by linarith
    field_simp
  have h_alg2 : 1 - 1 / (x + 1) = x / (x + 1) := by
    have : x + 1 ≠ 0 := by linarith
    field_simp
    ring
  have h_prod : x / (x + 1) = (x - 1) / x * (1 + 1 / (x ^ 2 - 1)) := by
    have : x ≠ 0 := by linarith
    have : x + 1 ≠ 0 := by linarith
    have : x ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have h_bernoulli : 1 + (n : ℝ) * (1 / (x ^ 2 - 1)) ≤ (1 + 1 / (x ^ 2 - 1)) ^ n := by
    have ha : (-2 : ℝ) ≤ 1 / (x ^ 2 - 1) := by
      have : 0 ≤ 1 / (x ^ 2 - 1) := by positivity
      linarith
    exact one_add_mul_le_pow ha n
  have h_ineq1 : 1 ≤ x / (x + 1) * (1 + (n : ℝ) * (1 / (x ^ 2 - 1))) := by
    have h_id : x / (x + 1) * (1 + x * (1 / (x ^ 2 - 1))) - 1 = 1 / ((x + 1) ^ 2 * (x - 1)) := by
      have : x + 1 ≠ 0 := by linarith
      have : x - 1 ≠ 0 := by linarith
      have : x ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp
      ring
    have h_pos : 0 ≤ 1 / ((x + 1) ^ 2 * (x - 1)) := by positivity
    linarith
  have h_ineq2 : 1 ≤ x / (x + 1) * (1 + 1 / (x ^ 2 - 1)) ^ n := by
    have h_pos : 0 ≤ x / (x + 1) := by positivity
    calc 1 ≤ x / (x + 1) * (1 + (n : ℝ) * (1 / (x ^ 2 - 1))) := h_ineq1
         _ ≤ x / (x + 1) * (1 + 1 / (x ^ 2 - 1)) ^ n := mul_le_mul_of_nonneg_left h_bernoulli h_pos

  have h_pow_nonneg : 0 ≤ ((x - 1) / x) ^ n := by positivity

  have h_main : ((x - 1) / x) ^ n ≤ (x / (x + 1)) ^ (n + 1) := by
    calc ((x - 1) / x) ^ n = ((x - 1) / x) ^ n * 1 := (mul_one _).symm
      _ ≤ ((x - 1) / x) ^ n * (x / (x + 1) * (1 + 1 / (x ^ 2 - 1)) ^ n) :=
        mul_le_mul_of_nonneg_left h_ineq2 h_pow_nonneg
      _ = x / (x + 1) * (((x - 1) / x) * (1 + 1 / (x ^ 2 - 1))) ^ n := by
        rw [mul_pow]
        ring
      _ = x / (x + 1) * (x / (x + 1)) ^ n := by rw [← h_prod]
      _ = (x / (x + 1)) ^ (n + 1) := by rw [mul_comm, ← pow_succ]

  have h_cast : ((n + 1 : ℕ) : ℝ) = x + 1 := by simp [x]
  rw [h_cast]
  rw [h_alg1, h_alg2]
  exact h_main

/-- Monotonicity of the sequence (1 - 1/n)^n. -/
theorem k_cost_ratio_mono (n k : ℕ) (hn : 0 < n) (hnk : n ≤ k) :
    (1 - 1 / (n : ℝ)) ^ n ≤ (1 - 1 / (k : ℝ)) ^ k := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · -- n = 1
    have hn1' : n = 1 := by omega
    have h_lhs : (1 - 1 / (n : ℝ)) ^ n = 0 := by rw [hn1']; norm_num
    rw [h_lhs]
    have hk : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < k := by positivity
    have h1 : 1 / (k : ℝ) ≤ 1 := by
      rw [div_le_one hk_pos]
      exact_mod_cast hk
    have h2 : 0 ≤ 1 - 1 / (k : ℝ) := by linarith
    exact pow_nonneg h2 k
  · -- 2 ≤ n
    obtain ⟨d, rfl⟩ := Nat.le.dest hnk
    clear hnk
    induction d with
    | zero =>
      rw [add_zero]
    | succ d ih =>
      rw [← add_assoc]
      apply le_trans ih
      apply k_cost_ratio_mono_step
      have : 2 ≤ n := hn2
      omega
