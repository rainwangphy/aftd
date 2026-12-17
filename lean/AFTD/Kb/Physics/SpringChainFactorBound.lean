import AFTD.Prelude

/-!
# spring_chain_factor_bound

Topic: classical_mechanics   Node: 52b66a4ebb8c

Provenance: helper lemma. step towards spring_chain_remote_weight_ratio

For each changed index l with u_l, v_l ≥ n/B and |v_l - u_l| ≤ 4, the rational factor (v_l²/u_l²)((u_l²−u_j²)/(v_l²−u_j²)) deviates from 1 by at most 200 B⁵ u_j² / n³.
-/

set_option maxHeartbeats 1200000

/-- Single-factor bound on the relative weight ratio at frequency l. -/
theorem spring_chain_factor_bound (B : ℝ) (pb : 1 ≤ B) {n : ℕ} (pn : 1 ≤ n)
    {uj ul vl : ℝ} (huj : 0 ≤ uj) (huj_le : uj ≤ (n:ℝ) / (2 * B))
    (hul : (n:ℝ) / B ≤ ul) (hvl : (n:ℝ) / B ≤ vl)
    (hul_top : ul ≤ B * n) (hvl_top : vl ≤ B * n)
    (hdiff : |vl - ul| ≤ 4) :
    |(vl^2 / ul^2) * ((ul^2 - uj^2) / (vl^2 - uj^2)) - 1| ≤
      200 * B^5 * uj^2 / (n:ℝ)^3 := by
  have bp : 0<B := by linarith
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have up := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)/B) hul
  have vp := lt_of_lt_of_le (by positivity : 0 < (n:ℝ)/B) hvl
  have hj : 2*uj≤vl := by
    have hh := (le_div_iff₀ (by positivity : 0<2*B)).mp huj_le
    have m := (div_le_iff₀ bp).mp hvl
    apply le_of_mul_le_mul_right _ bp
    nlinarith
  have hp : vl^2/2 ≤ vl^2-uj^2 := by nlinarith
  have dp := lt_of_lt_of_le (by positivity : 0<vl^2/2) hp
  have eq : vl^2 / ul^2 * ((ul^2 - uj^2) / (vl^2 - uj^2)) - 1 =
      (ul-vl)*(ul+vl)*uj^2/(ul^2*(vl^2-uj^2)) := by field_simp;ring
  rw [eq,abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0<ul+vl),
    abs_of_nonneg (sq_nonneg uj),abs_of_pos (by positivity : 0<ul^2*(vl^2-uj^2)),abs_sub_comm]
  calc
    _ ≤ 4*(2*B*n)*uj^2 / (((n:ℝ)/B)^2 * (((n:ℝ)/B)^2/2)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · have : ul+vl ≤ 2*B*n := by linarith
        gcongr
      · apply mul_le_mul _ _ (by positivity) (by positivity)
        · gcongr
        exact le_trans (by gcongr) hp
    _ = 16 * B^5 * uj^2 / (n:ℝ)^3 := by field_simp;ring
    _ ≤ _ := by gcongr; norm_num
