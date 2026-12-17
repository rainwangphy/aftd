import AFTD.Prelude
import AFTD.Kb.Tcs.ExpectedDistinctPartialSums
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# expected_distinct_partial_sums_zmod_one

Topic: combinatorics   Node: cedcc41eb727

Provenance: helper lemma. arXiv:2612.22191, Section 1

For the trivial group ZMod 1 of order 1, the expected number of distinct partial sums expected_distinct_partial_sums (ZMod 1) is equal to 1.
-/

/-- The expected number of distinct partial sums for the trivial group of order 1 is 1. -/
theorem expected_distinct_partial_sums_zmod_one :
    expected_distinct_partial_sums (ZMod 1) = 1 := by
  rw [expected_distinct_partial_sums, ZMod.card]
  simp
  have e : Fin 1 ≃ ZMod 1 :=
    Fintype.equivOfCardEq (by simp)
  rw [Fintype.card_equiv e]
  simp
