import AFTD.Prelude
import AFTD.Kb.Tcs.ContentionGaussianMomentGamma

/-!
# contention_gaussian_moment_gamma_lt_half

Topic: online_algorithms   Node: 991e73e57aeb

Provenance: formalization of a published result. Source: arXiv:2612.01408, OP-3052

The seven-wise contention resolution constant gamma is strictly less than 1/2.
-/

/-- The seven-wise contention constant γ is strictly below 1/2, establishing the second threshold. -/
theorem contention_gaussian_moment_gamma_lt_half : contention_gaussian_moment_gamma < 1 / 2 := by
  unfold contention_gaussian_moment_gamma
  let A : ℝ := (3 + √6) * √(3 - √6)
  let B : ℝ := (3 - √6) * √(3 + √6)
  have hs : (√6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6_nn : 0 ≤ √6 := Real.sqrt_nonneg 6
  have h6_lt : √6 < (3 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h3m6 : 0 ≤ 3 - √6 := by linarith
  have h3p6 : 0 ≤ 3 + √6 := by linarith
  have hA_nn : 0 ≤ A := mul_nonneg h3p6 (Real.sqrt_nonneg _)
  have hB_nn : 0 ≤ B := mul_nonneg h3m6 (Real.sqrt_nonneg _)
  have hAB_nn : 0 ≤ A + B := add_nonneg hA_nn hB_nn
  have hA2 : A ^ 2 = 9 + 3 * √6 := by
    calc A ^ 2
      _ = (3 + √6) ^ 2 * (√(3 - √6)) ^ 2 := mul_pow (3 + √6) (√(3 - √6)) 2
      _ = (3 + √6) ^ 2 * (3 - √6) := by rw [Real.sq_sqrt h3m6]
      _ = 9 + 3 * √6 := by linear_combination -(√6 + 3) * hs
  have hB2 : B ^ 2 = 9 - 3 * √6 := by
    calc B ^ 2
      _ = (3 - √6) ^ 2 * (√(3 + √6)) ^ 2 := mul_pow (3 - √6) (√(3 + √6)) 2
      _ = (3 - √6) ^ 2 * (3 + √6) := by rw [Real.sq_sqrt h3p6]
      _ = 9 - 3 * √6 := by linear_combination (√6 - 3) * hs
  have hAB : A * B = 3 * √3 := by
    have hprod : √(3 - √6) * √(3 + √6) = √3 := by
      rw [← Real.sqrt_mul h3m6]
      congr 1
      linear_combination -hs
    have hfront : (3 + √6) * (3 - √6) = 3 := by
      linear_combination -hs
    calc A * B
      _ = ((3 + √6) * (3 - √6)) * (√(3 - √6) * √(3 + √6)) := by ring
      _ = 3 * √3 := by rw [hfront, hprod]
  have h_sum_sq : (A + B) ^ 2 < 6 ^ 2 := by
    have h3_lt : √3 < (3 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    calc (A + B) ^ 2
      _ = A ^ 2 + 2 * (A * B) + B ^ 2 := by ring
      _ = (9 + 3 * √6) + 2 * (3 * √3) + (9 - 3 * √6) := by rw [hA2, hB2, hAB]
      _ = 18 + 6 * √3 := by ring
      _ < 36 := by linarith
      _ = 6 ^ 2 := by norm_num
  have h_sum : A + B < 6 := by
    rwa [sq_lt_sq₀ hAB_nn (by norm_num)] at h_sum_sq
  linarith
