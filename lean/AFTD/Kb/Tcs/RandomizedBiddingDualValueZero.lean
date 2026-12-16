import AFTD.Prelude
import AFTD.Kb.Tcs.RandomizedBiddingDualValue
import AFTD.Kb.Tcs.NonclairvoyantSchedulingRatioBoundOfLargeIndex

/-!
# randomized_bidding_dual_value_zero

Topic: online_algorithms   Node: 411f38211212

Provenance: helper lemma. step towards randomized_online_bidding_sharp_gap

At n = 0 the supremum defining randomized_bidding_dual_value is taken over the empty set: the normalisation sum over an empty range is 0, which cannot equal 1, so the value is 0 by Lean's sSup convention.
-/

/-- The dual value at n = 0 is the sSup of an empty set and hence 0. -/
theorem randomized_bidding_dual_value_zero : randomized_bidding_dual_value 0 = 0 := by first | exact nonclairvoyant_scheduling_ratio_bound_of_large_index | (apply nonclairvoyant_scheduling_ratio_bound_of_large_index <;> assumption) | (apply nonclairvoyant_scheduling_ratio_bound_of_large_index <;> simp_all) | simpa using nonclairvoyant_scheduling_ratio_bound_of_large_index | (simp only [randomized_bidding_dual_value] at *; first | exact nonclairvoyant_scheduling_ratio_bound_of_large_index | (apply nonclairvoyant_scheduling_ratio_bound_of_large_index <;> assumption) | (apply nonclairvoyant_scheduling_ratio_bound_of_large_index <;> simp_all) | simpa using nonclairvoyant_scheduling_ratio_bound_of_large_index)
