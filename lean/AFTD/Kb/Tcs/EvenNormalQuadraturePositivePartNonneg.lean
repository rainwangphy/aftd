import AFTD.Prelude
import AFTD.Kb.Tcs.EvenNormalQuadraturePositivePart

/-!
# even_normal_quadrature_positive_part_nonneg

Topic: online_algorithms   Node: 6c69bd11d1a0

Provenance: helper lemma. step towards prior_blind_uniform_contention_four_order_plateaus

The positive-part coefficient of any even-order standard-normal quadrature is nonnegative.
-/

-- none

/-- Sanity lemma for the quadrature coefficient: the sum of positive-node contributions is nonnegative. -/
theorem even_normal_quadrature_positive_part_nonneg (r : ℕ) :
    0 ≤ even_normal_quadrature_positive_part r := by
  unfold even_normal_quadrature_positive_part
  dsimp only
  apply Finset.sum_nonneg
  intro z hz
  have hz0 : 0 < z := (Finset.mem_filter.1 hz).2
  positivity
