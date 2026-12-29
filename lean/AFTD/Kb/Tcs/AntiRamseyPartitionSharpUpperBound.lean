import AFTD.Prelude
import AFTD.Kb.Tcs.AntiRamseyPartitionNumber
import AFTD.Kb.Tcs.RainbowZeroSumFreeNumber
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFromSixteen
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpTenTwelve
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpOddMiddle
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpSixSeven
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpFive
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpEight
import AFTD.Kb.Tcs.AntiRamseyPartitionSharpNine

/-!
# anti_ramsey_partition_sharp_upper_bound

Topic: combinatorics   Node: d9efd34f5728

Provenance: formalization of a published result. Source: Janjić, Kamčev and Tukara, Anti-Ramsey problems for matchings, partitions and linear equations, arXiv:2612.30376, Question 6.1, equation (6.1) (open conjecture).

For every natural number r ≥ 5, let m = ⌈r/2⌉. The maximum number of colours in a colouring of the nonempty proper subsets of an r-element set with no rainbow partition is at most binom(r−1,m) + c(m), where c(m) is the maximum number of colours in a colouring of the nonzero elements of Z/mZ with no nonempty zero-sum subset of pairwise distinct colours.
-/

theorem anti_ramsey_partition_sharp_upper_bound (r : ℕ) (hr : 5 ≤ r) :
    anti_ramsey_partition_number r ≤
      (r - 1).choose ((r + 1) / 2) + rainbow_zero_sum_free_number ((r + 1) / 2) := by
  by_cases h : 16 ≤ r ∨ r = 14
  · exact anti_ramsey_partition_sharp_from_sixteen r h
  by_cases e : r = 10 ∨ r = 12
  · exact anti_ramsey_partition_sharp_ten_twelve r e
  by_cases o : r = 11 ∨ r = 13 ∨ r = 15
  · exact anti_ramsey_partition_sharp_odd_middle r o
  by_cases l : r = 6 ∨ r = 7
  · exact anti_ramsey_partition_sharp_six_seven r l
  rcases (by omega : r = 5 ∨ r = 8 ∨ r = 9) with rfl|rfl|rfl
  · exact anti_ramsey_partition_sharp_five
  · exact anti_ramsey_partition_sharp_eight
  exact anti_ramsey_partition_sharp_nine
