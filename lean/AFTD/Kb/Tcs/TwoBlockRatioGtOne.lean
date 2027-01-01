import AFTD.Prelude

/-!
# two_block_ratio_gt_one

Topic: combinatorics   Node: 54ec39fc1e1a

Provenance: formalization of a published result. Source: arXiv:2612.51107 Section 2.1, proof of Theorem 2.1

For every integer m >= 5, the ratio (1/2) * (1 + 1/(m-2))^{m-2} * ((m-1)^3 / (m^2 * (m-2))) * (1 - 1/(m-1)^m) strictly exceeds 1.
-/

lemma two_block_ratio_gt_one_one_add_sq_le_pow (a : ℚ) (ha : 0 ≤ a) (n : ℕ) :
    1 + (n : ℚ) * a + ((n : ℚ) * ((n : ℚ) - 1) / 2) * a ^ 2 ≤ (1 + a) ^ n := by
  induction' n with n ih
  · simp
  · have h_pos : 0 ≤ ((n : ℚ) * ((n : ℚ) - 1) / 2) * a ^ 3 := by
      rcases n with _ | n
      · simp
      · have : 0 ≤ (n : ℚ) := Nat.cast_nonneg n
        have : 0 ≤ ((n + 1 : ℕ) : ℚ) := by positivity
        have : 0 ≤ (((n + 1 : ℕ) : ℚ) - 1) := by simp
        positivity
    have h_prod : (1 + (n : ℚ) * a + ((n : ℚ) * ((n : ℚ) - 1) / 2) * a ^ 2) * (1 + a) ≤ (1 + a) ^ (n + 1) := by
      rw [pow_succ (1 + a) n]
      have : 0 ≤ 1 + a := by linarith
      exact mul_le_mul_of_nonneg_right ih this
    have h_expand : (1 + (n : ℚ) * a + ((n : ℚ) * ((n : ℚ) - 1) / 2) * a ^ 2) * (1 + a) =
        1 + ((n + 1 : ℕ) : ℚ) * a + (((n + 1 : ℕ) : ℚ) * (((n + 1 : ℕ) : ℚ) - 1) / 2) * a ^ 2 +
        ((n : ℚ) * ((n : ℚ) - 1) / 2) * a ^ 3 := by
      push_cast
      ring
    linarith

lemma two_block_ratio_gt_one_m_factor2_bound (m : ℕ) (hm : 6 ≤ m) :
    (5 * (m : ℚ) - 11) / (2 * ((m : ℚ) - 2)) ≤ (1 + 1 / (m - 2 : ℚ)) ^ (m - 2) := by
  have hm2_pos : 0 < (m : ℚ) - 2 := by
    have : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    linarith
  have ha : 0 ≤ 1 / ((m : ℚ) - 2) := by positivity
  have h_pow := two_block_ratio_gt_one_one_add_sq_le_pow (1 / ((m : ℚ) - 2)) ha (m - 2)
  have h_cast : ((m - 2 : ℕ) : ℚ) = (m : ℚ) - 2 := Nat.cast_sub (by omega)
  rw [h_cast] at h_pow
  have h_alg : 1 + ((m : ℚ) - 2) * (1 / ((m : ℚ) - 2)) +
      (((m : ℚ) - 2) * (((m : ℚ) - 2) - 1) / 2) * (1 / ((m : ℚ) - 2)) ^ 2 =
      (5 * (m : ℚ) - 11) / (2 * ((m : ℚ) - 2)) := by
    field_simp
    ring
  linarith

lemma two_block_ratio_gt_one_poly_diff_pos (m : ℚ) (hm : 6 ≤ m) :
    (4 * m ^ 2 * (m - 2) ^ 2) + 70 < (5 * m - 11) * (m - 1) ^ 3 := by
  have hx : 0 ≤ m - 6 := by linarith
  have h1 : (5 * m - 11) * (m - 1) ^ 3 - 4 * m ^ 2 * (m - 2) ^ 2 =
      (m - 6) ^ 4 + 14 * (m - 6) ^ 3 + 68 * (m - 6) ^ 2 + 130 * (m - 6) + 71 := by ring
  have h2 : 71 ≤ (m - 6) ^ 4 + 14 * (m - 6) ^ 3 + 68 * (m - 6) ^ 2 + 130 * (m - 6) + 71 := by
    have : 0 ≤ (m - 6) ^ 4 := by positivity
    have : 0 ≤ 14 * (m - 6) ^ 3 := by positivity
    have : 0 ≤ 68 * (m - 6) ^ 2 := by positivity
    have : 0 ≤ 130 * (m - 6) := by positivity
    linarith
  linarith

lemma two_block_ratio_gt_one_num_le_pow (m : ℕ) (hm : 6 ≤ m) :
    (5 * (m : ℚ) - 11) * ((m : ℚ) - 1) ^ 3 ≤ ((m : ℚ) - 1) ^ m := by
  have hm_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm1_ge_one : (1 : ℚ) ≤ (m : ℚ) - 1 := by linarith
  have h_quad : 5 * (m : ℚ) - 11 ≤ ((m : ℚ) - 1) ^ 2 := by
    have : ((m : ℚ) - 1) ^ 2 - (5 * (m : ℚ) - 11) = ((m : ℚ) - 3) * ((m : ℚ) - 4) := by ring
    have h3 : 0 ≤ (m : ℚ) - 3 := by linarith
    have h4 : 0 ≤ (m : ℚ) - 4 := by linarith
    nlinarith
  have h_step1 : (5 * (m : ℚ) - 11) * ((m : ℚ) - 1) ^ 3 ≤ ((m : ℚ) - 1) ^ 2 * ((m : ℚ) - 1) ^ 3 := by
    have : 0 ≤ ((m : ℚ) - 1) ^ 3 := by positivity
    nlinarith
  have h_step2 : ((m : ℚ) - 1) ^ 2 * ((m : ℚ) - 1) ^ 3 = ((m : ℚ) - 1) ^ 5 := by ring
  have h_step3 : ((m : ℚ) - 1) ^ 5 ≤ ((m : ℚ) - 1) ^ m := by
    have : 5 ≤ m := by omega
    exact pow_le_pow_right₀ hm1_ge_one this
  linarith

lemma two_block_ratio_gt_one_main_ineq_for_ge_six (m : ℕ) (hm : 6 ≤ m) :
    1 < (1 / 2 : ℚ) * (1 + 1 / (m - 2 : ℚ)) ^ (m - 2) *
      ((m - 1 : ℚ) ^ 3 / ((m : ℚ) ^ 2 * (m - 2 : ℚ))) *
      (1 - 1 / ((m - 1 : ℚ) ^ m)) := by
  have hm_q : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hm1_pos : 0 < (m : ℚ) - 1 := by linarith
  have hm2_pos : 0 < (m : ℚ) - 2 := by linarith
  have hm_pos : 0 < (m : ℚ) := by linarith
  have hpow_pos : 0 < ((m : ℚ) - 1) ^ m := by positivity
  set N := (5 * (m : ℚ) - 11) * ((m : ℚ) - 1) ^ 3 with hN_def
  set D := 4 * (m : ℚ) ^ 2 * ((m : ℚ) - 2) ^ 2 with hD_def
  set P := ((m : ℚ) - 1) ^ m with hP_def
  have hD_pos : 0 < D := by positivity
  have h_diff : D + 70 < N := two_block_ratio_gt_one_poly_diff_pos (m : ℚ) hm_q
  have hN_pos : 0 < N := by
    have : 0 < 5 * (m : ℚ) - 11 := by linarith
    positivity
  have hN_le_P : N ≤ P := two_block_ratio_gt_one_num_le_pow m hm
  have hN_div_P_le_one : N / P ≤ 1 := by
    exact (div_le_one hpow_pos).mpr hN_le_P
  have h_sub : D < N * (1 - 1 / P) := by
    have : N * (1 - 1 / P) = N - N / P := by ring
    rw [this]
    linarith
  have h_ratio : 1 < N * (1 - 1 / P) / D := by
    exact (one_lt_div hD_pos).mpr h_sub
  have h_alg_prod : N * (1 - 1 / P) / D =
      (1 / 2 : ℚ) * ((5 * (m : ℚ) - 11) / (2 * ((m : ℚ) - 2))) *
      (((m : ℚ) - 1) ^ 3 / ((m : ℚ) ^ 2 * ((m : ℚ) - 2))) * (1 - 1 / P) := by
    field_simp [D]
    ring
  have h_factor2 := two_block_ratio_gt_one_m_factor2_bound m hm
  have h_factor3_nonneg : 0 ≤ ((m : ℚ) - 1) ^ 3 / ((m : ℚ) ^ 2 * ((m : ℚ) - 2)) := by positivity
  have h_factor4_nonneg : 0 ≤ 1 - 1 / P := by
    have : 1 / P ≤ 1 := by
      rw [div_le_one hpow_pos]
      have : (1 : ℚ) ≤ ((m : ℚ) - 1) ^ m := by
        have : (1 : ℚ) ≤ (m : ℚ) - 1 := by linarith
        have : (1 : ℚ) = 1 ^ m := by simp
        rw [this]
        exact pow_le_pow_left₀ (by linarith) (by linarith) m
      linarith
    linarith
  have h_lower : N * (1 - 1 / P) / D ≤
      (1 / 2 : ℚ) * (1 + 1 / (m - 2 : ℚ)) ^ (m - 2) *
      (((m : ℚ) - 1) ^ 3 / ((m : ℚ) ^ 2 * ((m : ℚ) - 2))) * (1 - 1 / P) := by
    rw [h_alg_prod]
    have h1 : 0 ≤ (1 / 2 : ℚ) := by positivity
    gcongr
  change 1 < (1 / 2 : ℚ) * (1 + 1 / (m - 2 : ℚ)) ^ (m - 2) *
      (((m : ℚ) - 1) ^ 3 / ((m : ℚ) ^ 2 * ((m : ℚ) - 2))) * (1 - 1 / P)
  linarith

/-- For all m >= 5, the two-block ratio strictly exceeds 1. -/
theorem two_block_ratio_gt_one (m : ℕ) (hm : 5 ≤ m) :
  1 < (1 / 2 : ℚ) * (1 + 1 / (m - 2 : ℚ)) ^ (m - 2) *
    ((m - 1 : ℚ) ^ 3 / ((m : ℚ) ^ 2 * (m - 2 : ℚ))) *
    (1 - 1 / ((m - 1 : ℚ) ^ m)) := by
  rcases le_iff_eq_or_lt.mp hm with rfl | hm_lt
  · norm_num
  · exact two_block_ratio_gt_one_main_ineq_for_ge_six m (by omega)
