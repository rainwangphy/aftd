import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.FirstPriceRevenueShortfallBound

/-!
# firstPriceRevenueShortfallBound_of_le

Topic: mechanism_design   Node: 3f5a750296ff

Provenance: helper lemma. scout/2612-11418-a-square-root-revenue-shortfall-in-first-price-auctions.md:116

For 0 <= u <= M and M >= 0, the shortfall bound function h_M(u) equals 2*sqrt(M*u) - u.
-/

/-- Evaluation of h_M(u) = 2*sqrt(Mu) - u on the interval [0, M]. -/
theorem firstPriceRevenueShortfallBound_of_le {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) (hle : u ≤ M) :
    firstPriceRevenueShortfallBound M u = 2 * Real.sqrt (M * u) - u := by
  unfold firstPriceRevenueShortfallBound
  have hsqrt_le : Real.sqrt u ≤ Real.sqrt M := Real.sqrt_le_sqrt hle
  have hsub_nonneg : 0 ≤ Real.sqrt M - Real.sqrt u := sub_nonneg.mpr hsqrt_le
  rw [max_eq_left hsub_nonneg]
  have h1 : (Real.sqrt M - Real.sqrt u) ^ 2 = (Real.sqrt M) ^ 2 - 2 * (Real.sqrt M * Real.sqrt u) + (Real.sqrt u) ^ 2 := by ring
  rw [h1]
  rw [Real.sq_sqrt hM, Real.sq_sqrt hu]
  rw [← Real.sqrt_mul hM]
  ring
