import AFTD.Prelude

/-!
# ccz_flower_envelope_decay

Topic: quantum_mechanics   Node: 34338d21b4e5

Provenance: helper lemma. arXiv:2506.20075 Section VIII

For every fixed gate success probability 0 < p < 1, the bipartite negativity decay envelope (1/2)(1 - p + p^2)^(m/2) tends to 0 as m → ∞.
-/

/-- The bipartite negativity decay envelope tends to 0 as m → ∞ for fixed p ∈ (0, 1). -/
theorem ccz_flower_envelope_decay
    (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    Filter.Tendsto
      (fun m : ℕ => (1 / 2 : ℝ) * (1 - p + p ^ 2) ^ ((m : ℝ) / 2))
      Filter.atTop (nhds 0) := by
  have hb0 : -1 < 1 - p + p ^ 2 := by nlinarith
  have hb1 : 1 - p + p ^ 2 < 1 := by nlinarith
  have h_rpow : Filter.Tendsto (fun x : ℝ => (1 - p + p ^ 2) ^ x) Filter.atTop (nhds 0) :=
    tendsto_rpow_atTop_of_base_lt_one (1 - p + p ^ 2) hb0 hb1
  have h_div : Filter.Tendsto (fun m : ℕ => (m : ℝ) / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop
  have h_comp : Filter.Tendsto (fun m : ℕ => (1 - p + p ^ 2) ^ ((m : ℝ) / 2)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.comp h_rpow h_div
  simpa using h_comp.const_mul (1 / 2 : ℝ)
