import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceRevenueShortfallBound

/-!
# firstPriceRevenueShortfallBound_of_ge

Topic: mechanism_design   Node: b3ba14d84cca

Provenance: helper lemma. scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:116

When u >= M, the shortfall bound function h_M(u) equals M.
-/

/-- Evaluation of h_M(u) = M when u >= M. -/
theorem firstPriceRevenueShortfallBound_of_ge {M u : ℝ} (hu : M ≤ u) :
    firstPriceRevenueShortfallBound M u = M := by
  unfold firstPriceRevenueShortfallBound
  have h : Real.sqrt M ≤ Real.sqrt u := Real.sqrt_le_sqrt hu
  have h2 : Real.sqrt M - Real.sqrt u ≤ 0 := sub_nonpos.mpr h
  rw [max_eq_right h2]
  ring
