import AFTD.Prelude
import AFTD.Kb.Tcs.ExpectedDistinctPartialSums
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# expected_distinct_partial_sums_diff_order_four

Topic: combinatorics   Node: 03944702f40e

Provenance: helper lemma. arXiv:2612.22191, Section 2.3

The absolute difference between the expected numbers of distinct partial sums for the two non-isomorphic abelian groups of order 4, namely ZMod 4 and ZMod 2 × ZMod 2, equals 1 / 6.
-/

/-- The exact difference between expected distinct partial sums for the two abelian groups of order 4 is 1/6. -/
theorem expected_distinct_partial_sums_diff_order_four :
    |expected_distinct_partial_sums (ZMod 4) - expected_distinct_partial_sums (ZMod 2 × ZMod 2)| = 1 / 6 := by
  have h1 : expected_distinct_partial_sums (ZMod 4) = 17 / 6 := by
    unfold expected_distinct_partial_sums
    rw [← Nat.cast_sum]
    have h : (∑ x : Fin (Fintype.card (ZMod 4)) ≃ ZMod 4,
      (Finset.image (fun k => ∑ j ≤ k, x j) Finset.univ).card) = 68 := by decide
    rw [h]
    norm_num
  have h2 : expected_distinct_partial_sums (ZMod 2 × ZMod 2) = 3 := by
    unfold expected_distinct_partial_sums
    rw [← Nat.cast_sum]
    have h : (∑ x : Fin (Fintype.card (ZMod 2 × ZMod 2)) ≃ (ZMod 2 × ZMod 2),
      (Finset.image (fun k => ∑ j ≤ k, x j) Finset.univ).card) = 72 := by decide
    rw [h]
    norm_num
  rw [h1, h2]
  norm_num
