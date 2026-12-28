import AFTD.Prelude
import AFTD.Kb.Tcs.VarianceDistinctPartialSums
import AFTD.Kb.Tcs.ExpectedDistinctPartialSums
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# variance_distinct_partial_sums_zmod_three

Topic: combinatorics   Node: 267e869ee490

Provenance: helper lemma. folklore

For the three-element cyclic group ZMod 3, the variance of the number of distinct partial sums of a uniformly random permutation of its elements is equal to 0.
-/

/-- The variance of the number of distinct partial sums for ZMod 3 is 0. -/
theorem variance_distinct_partial_sums_zmod_three :
    variance_distinct_partial_sums (ZMod 3) = 0 := by
  unfold variance_distinct_partial_sums expected_distinct_partial_sums
  have h : ((∑ x : Fin (Fintype.card (ZMod 3)) ≃ ZMod 3,
    (Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card ^ 2) = 24) ∧
    ((∑ x : Fin (Fintype.card (ZMod 3)) ≃ ZMod 3,
    (Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card) = 12) := by decide
  have h1 : (∑ x : Fin (Fintype.card (ZMod 3)) ≃ ZMod 3,
    ((Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card : ℚ) ^ 2) = 24 := by
    exact_mod_cast h.1
  have h2 : (∑ x : Fin (Fintype.card (ZMod 3)) ≃ ZMod 3,
    ((Finset.image (fun k => ∑ j ∈ Finset.Iic k, x j) Finset.univ).card : ℚ)) = 12 := by
    exact_mod_cast h.2
  rw [h1, h2]
  norm_num
