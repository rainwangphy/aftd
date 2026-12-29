import AFTD.Prelude

/-!
# odd_carousel_binomial_ratio_tendsto

Topic: combinatorics   Node: 43e715bddae0

Provenance: helper lemma. step towards odd_carousel_regular_extremum

As n tends to infinity, the ratio of B(n) = choose(⌊(n+m)/2⌋, m) + choose(⌊(n+m-1)/2⌋, m) to choose(n, m) tends to 1 / 4^k, by asymptotic equivalence of binomial coefficients.
-/

/-- As n tends to infinity, the ratio of B(n) to choose(n, m) tends to 1 / 4^k. -/
theorem odd_carousel_binomial_ratio_tendsto (k : ℕ) (hk : 1 ≤ k) :
    let m := 2 * k + 1
    let B := fun n : ℕ => ((n + m) / 2).choose m + ((n + m - 1) / 2).choose m
    Filter.Tendsto (fun n : ℕ => (B n : ℝ) / (n.choose m : ℝ))
      Filter.atTop (nhds (((4 : ℝ) ^ k)⁻¹)) := by
  intro m B
  have half (f : ℕ → ℕ) (hf : ∀ n, n ≤ 2 * f n ∧ 2 * f n ≤ n + m) :
      Filter.Tendsto (fun n : ℕ => ((f n).choose m : ℝ) / (n.choose m : ℝ))
        Filter.atTop (nhds ((1 / 2 : ℝ) ^ m)) := by
    have htop : Filter.Tendsto f Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 fun b => Filter.eventually_atTop.2 ⟨2*b, fun n hn => ?_⟩
      have := (hf n).1
      omega
    have hratio : Filter.Tendsto (fun n : ℕ => (f n : ℝ) / (n : ℝ))
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_add_mul_div_add_mul_atTop_nhds (0 : ℝ) 0 1 (by norm_num : (2 : ℝ) ≠ 0))
        (tendsto_add_mul_div_add_mul_atTop_nhds (m : ℝ) 0 1 (by norm_num : (2 : ℝ) ≠ 0)) ?_ ?_
      · intro n
        have h : (n : ℝ) ≤ 2 * (f n : ℝ) := by exact_mod_cast (hf n).1
        simp only [zero_add, one_mul, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
      · intro n
        have h : 2 * (f n : ℝ) ≤ (n : ℝ) + m := by exact_mod_cast (hf n).2
        simp only [zero_add, one_mul, div_mul_eq_div_div]
        exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
    have heq := ((isEquivalent_choose m).comp_tendsto htop).div (isEquivalent_choose m)
    refine heq.symm.tendsto_nhds ?_
    change Filter.Tendsto (fun n : ℕ =>
      ((f n : ℝ)^m / m.factorial) / ((n : ℝ)^m / m.factorial)) Filter.atTop
      (nhds ((1 / 2 : ℝ) ^ m))
    have hfac : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    simp only [div_div_div_cancel_right₀ hfac, ← div_pow]
    exact hratio.pow m
  have h₁ := half (fun n => (n + m) / 2) (by intro n; dsimp [m]; omega)
  have h₂ := half (fun n => (n + m - 1) / 2) (by intro n; dsimp [m]; omega)
  have hc : (1 / 2 : ℝ)^m + (1 / 2 : ℝ)^m = ((4 : ℝ)^k)⁻¹ := by
    dsimp [m]
    rw [pow_succ, pow_mul, show (1 / 2 : ℝ)^2 = 4⁻¹ by norm_num, inv_pow]
    ring
  simpa only [B, Nat.cast_add, add_div, hc] using h₁.add h₂
