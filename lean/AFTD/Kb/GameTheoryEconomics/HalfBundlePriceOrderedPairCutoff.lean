import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceBandReserve

/-!
# half_bundle_price_ordered_pair_cutoff

Topic: fair_division   Node: 7730578e05e2

Provenance: helper lemma. OP-4146. Sharpness of the scalar estimate in half_bundle_price_band_reserve, middle.md and experiments 83962, 83967 and 83969.

For a positive integer n, the inequality 4c/9 + Kc²/n ≤ c/2 + (c−1/3)² for K=1+2(c−1/3)/3 holds over the entire interval 1/3 ≤ c ≤ 7/15 exactly when n ≥ 7. Moreover there is a c in that interval where the proposed smaller fee L=c/2+3(c−1/3)²/4 is below 4c/9+Kc²/6 and the corresponding constants P₁=7/6−2c+1/18+(c−1/3)/2, P₂=7/6−3c+2L have P₂/3 < P₁−P₂.
-/

theorem half_bundle_price_ordered_pair_cutoff :
    (∀ n : ℕ, 0 < n →
      ((∀ c : ℝ, 1/3 ≤ c → c ≤ 7/15 →
          4*c/9 + HalfBand.scale c * c^2 / n ≤ HalfBand.groupFee c) ↔ 7 ≤ n)) ∧
    ∃ c : ℝ, 1/3 ≤ c ∧ c ≤ 7/15 ∧
      let L := c/2 + 3*(c-1/3)^2/4
      let P₁ := 7/6 - 2*c + (1/18 + (c-1/3)/2)
      let P₂ := 7/6 - 3*c + 2*L
      L < 4*c/9 + HalfBand.scale c * c^2 / 6 ∧ P₂/3 < P₁ - P₂ := by
  constructor
  · intro n hn
    constructor
    · intro h
      by_contra hsmall
      have h6 : (n : ℝ) ≤ 6 := by exact_mod_cast (show n ≤ 6 by omega)
      have hpos : (0 : ℝ) < n := by exact_mod_cast hn
      have bad := h (2/5) (by norm_num) (by norm_num)
      have hlow := div_le_div_of_nonneg_left
        (show 0 ≤ HalfBand.scale (2/5) * (2/5)^2 by norm_num [HalfBand.scale]) hpos h6
      have absurd := (add_le_add (le_refl (4*(2/5)/9)) hlow).trans bad
      norm_num [HalfBand.scale, HalfBand.groupFee] at absurd
    · intro h7 c h u
      apply le_trans _ (HalfBand.long4 h u)
      exact add_le_add le_rfl (div_le_div_of_nonneg_left
        (mul_nonneg (HalfBand.scale_pos h).le (sq_nonneg c))
        (by norm_num) (by exact_mod_cast h7))
  · refine ⟨7/15, by norm_num, le_rfl, ?_⟩
    norm_num [HalfBand.scale]
