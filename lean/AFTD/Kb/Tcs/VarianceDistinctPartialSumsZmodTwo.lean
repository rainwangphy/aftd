import AFTD.Prelude
import AFTD.Kb.Tcs.VarianceDistinctPartialSums
import AFTD.Kb.Tcs.ExpectedDistinctPartialSums
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# variance_distinct_partial_sums_zmod_two

Topic: combinatorics   Node: 193ec8addd71

Provenance: helper lemma. folklore

For the two-element cyclic group ZMod 2, the variance of the number of distinct partial sums of a uniformly random permutation of its elements is equal to 1 / 4.
-/

/-- The variance of the number of distinct partial sums for ZMod 2 is 1/4. -/
theorem variance_distinct_partial_sums_zmod_two :
    variance_distinct_partial_sums (ZMod 2) = 1 / 4 := by
  unfold variance_distinct_partial_sums expected_distinct_partial_sums
  have h1 : (∑ x : Fin (Fintype.card (ZMod 2)) ≃ ZMod 2,
    ((Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card : ℚ) ^ 2) = 5 := by
    have h : (∑ x : Fin (Fintype.card (ZMod 2)) ≃ ZMod 2,
      (Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card ^ 2) = 5 := by decide
    exact_mod_cast h
  have h2 : (∑ x : Fin (Fintype.card (ZMod 2)) ≃ ZMod 2,
    ((Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card : ℚ)) = 3 := by
    have h : (∑ x : Fin (Fintype.card (ZMod 2)) ≃ ZMod 2,
      (Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card) = 3 := by decide
    exact_mod_cast h
  rw [h1, h2]
  norm_num
