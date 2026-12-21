import AFTD.Prelude

/-!
# sum_ncg_price_margin

Topic: equilibria   Node: 87ec4a692e3f

Provenance: helper lemma. arXiv:2612.27395 Section 2.1, equations (8)–(9), helper for Proposition 2.2

For a positive price α at most 5P/6 and nonnegative new and dropped counts s,t, the purchase change plus the guaranteed lost targets minus sα/4 is at least α(s+t)/20.
-/

theorem sum_ncg_price_margin (P α s t : ℝ) (hα : 0 < α) (hP : α ≤ 5 * P / 6)
    (_hs : 0 ≤ s) (_ht : 0 ≤ t) :
    α / 20 * (s + t) ≤ (s - t) * α + max 0 (15 / 16 * t * P - 5 / 8 * s * P) - s * α / 4 := by
  have h : (21 / 20 * t - 7 / 10 * s) * α ≤ max 0 (15 / 16 * t * P - 5 / 8 * s * P) := by
    by_cases h : 0 ≤ 3 * t - 2 * s
    · apply le_trans _ (le_max_right _ _)
      have : 0 ≤ 5 / 16 * P - 7 / 20 * α := by linarith
      nlinarith only [mul_nonneg h this]
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hα.le) (le_max_left _ _)
  linarith
