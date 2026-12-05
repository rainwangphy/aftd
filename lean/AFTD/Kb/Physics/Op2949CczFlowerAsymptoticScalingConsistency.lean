import AFTD.Prelude

/-!
# op_2949_ccz_flower_asymptotic_scaling_consistency

Topic: quantum_mechanics   Node: 816385a78698

Provenance: helper lemma. arXiv:2506.20075 Section VIII

For every scaling parameter λ ≥ 0, the asymptotic negativity envelope (1/2)(1 - p + p^2)^(m/2) evaluated along the rare-failure path p = 1 - λ/m converges to exp(-λ/2)/2 as m → ∞.
-/

/-- The asymptotic negativity envelope along the rare-failure curve converges to exp(-λ/2)/2. -/
theorem op_2949_ccz_flower_asymptotic_scaling_consistency
    (lam : ℝ) (hlam : 0 ≤ lam) :
    Filter.Tendsto
      (fun m : ℕ => ((1 / 2 : ℝ) * (1 - (1 - lam / (m : ℝ)) + (1 - lam / (m : ℝ)) ^ 2) ^ ((m : ℝ) / 2)))
      Filter.atTop (nhds (Real.exp (-lam / 2) / 2)) := by
  have _ : 0 ≤ lam := hlam
  let B : ℝ → ℝ := fun y => -lam / (2 * y) + lam ^ 2 / (2 * y) ^ 2
  have hlim : Filter.Tendsto (fun y : ℝ => y * B y) Filter.atTop (nhds (-lam / 2)) := by
    have hB : (fun y : ℝ => y * B y)
        =ᶠ[Filter.atTop] fun y : ℝ => -lam / 2 + (lam ^ 2 / 4) * y⁻¹ := by
      filter_upwards [Filter.eventually_ne_atTop 0] with y hy
      dsimp [B]
      field_simp [hy]
      ring
    rw [Filter.tendsto_congr' hB]
    have h0 : Filter.Tendsto (fun y : ℝ => (lam ^ 2 / 4) * y⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (lam ^ 2 / 4)
    have h1 : Filter.Tendsto (fun y : ℝ => -lam / 2 + (lam ^ 2 / 4) * y⁻¹)
        Filter.atTop (nhds (-lam / 2 + 0)) :=
      tendsto_const_nhds.add h0
    simpa using h1
  have hmain := Real.tendsto_one_add_rpow_exp_of_tendsto hlim
  have hy : Filter.Tendsto (fun m : ℕ => (m : ℝ) / 2) Filter.atTop Filter.atTop := by
    exact tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have hcomp := hmain.comp hy
  have hcomp' : Filter.Tendsto
      (fun m : ℕ => (1 / 2 : ℝ) * (1 + B ((m : ℝ) / 2)) ^ ((m : ℝ) / 2))
      Filter.atTop (nhds (Real.exp (-lam / 2) / 2)) := by
    have := hcomp.const_mul (1 / 2 : ℝ)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
  refine hcomp'.congr' ?_
  filter_upwards with m
  have h2 : 2 * ((m : ℝ) / 2) = (m : ℝ) := by ring
  dsimp [B]
  rw [h2]
  ring_nf
