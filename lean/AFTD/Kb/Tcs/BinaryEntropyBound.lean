import AFTD.Prelude

/-!
# binary_entropy_bound

Topic: graphs   Node: 0a8708bfac28

Provenance: helper lemma. arXiv:2612.44476 Lemma 2.2

For any real number x such that 0 < x and x ≤ 1 / 2, we have 2 * x ≤ -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x).
-/

/-- For any x in (0, 1/2], the binary entropy function satisfies -x * log_2(x) - (1-x) * log_2(1-x) >= 2*x. -/
theorem binary_entropy_bound (x : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    2 * x ≤ -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.binEntropy :=
    Real.strictConcave_binEntropy.concaveOn
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_refl _, by norm_num⟩
  have hhalf : (2⁻¹ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have ha : 0 ≤ 1 - 2 * x := by linarith
  have hb : 0 ≤ 2 * x := by linarith
  have hab : (1 - 2 * x) + 2 * x = 1 := by ring
  have h_le := hcc.2 h0 hhalf ha hb hab
  have h_pt : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (2⁻¹ : ℝ) = x := by
    simp only [smul_eq_mul]
    ring
  rw [h_pt] at h_le
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv, mul_zero, zero_add] at h_le
  have hdiv : 2 * x ≤ Real.binEntropy x / Real.log 2 := (le_div_iff₀ hlog2).mpr h_le
  have heq : Real.binEntropy x / Real.log 2 = -x * Real.logb 2 x - (1 - x) * Real.logb 2 (1 - x) := by
    simp only [Real.binEntropy, Real.logb, Real.log_inv]
    ring
  rwa [heq] at hdiv
