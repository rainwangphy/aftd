import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorCPrime
import AFTD.Kb.Tcs.TwoColorCSet
import AFTD.Kb.Tcs.TwoColorPartition
import AFTD.Kb.Tcs.TwoColorCPrimeEqSmallestPartTableSum
import AFTD.Kb.Tcs.TwoColorTableValue313241PartOne
import AFTD.Kb.Tcs.TwoColorTableValue313241PartThree
import AFTD.Kb.Tcs.TwoColorTableValue313241PartsFiveSeven
import AFTD.Kb.Tcs.TwoColorTableValue313241PartsNineToSeventeen

/-!
# not_signed_positivity_two_color_partitions

Topic: combinatorics   Node: 6852b240ab0c

Provenance: original. Related work: Refutation of OP-3286, a question proposed here building on arXiv:2612.10649, Thm 1.4 (the paper proves signed positivity for k = 2, m = 2, 3 and does not ask this). Counterexample found by exact power-series computation, experiment 57665 (IN-1796, 2026-12-10): C'(3,13,241) = -451, C'(3,12,253) = -238, C'(3,11,269) = -366; none for k = 3, m <= 10, n < 330.

It is not true that for all integers k ≥ 3 and m ≥ 2 the signed count C'(k, m, n) of two-colour partitions (two_color_c_prime) is non-negative for every n ≥ m and strictly positive for all sufficiently large n. (Negation of the main statement of OP-3286. Computed counterexample, not yet proved in Lean: C'(3, 13, 241) = −451.)
-/

-- no local helpers; uses the table lemmas

theorem not_signed_positivity_two_color_partitions :
    ¬ ∀ k m : ℕ, 3 ≤ k → 2 ≤ m →
      ((∀ n, m ≤ n → 0 ≤ two_color_c_prime k m n) ∧ ∃ N, ∀ n, N ≤ n → 0 < two_color_c_prime k m n) := by
  intro h
  have h1 := (h 3 13 (by norm_num) (by norm_num)).1 241 (by norm_num)
  have hfilter : (Finset.range (241 + 1)).filter (fun s => s % 2 = 1 ∧ s * 13 ≤ 241) =
      {1, 3, 5, 7, 9, 11, 13, 15, 17} := by decide
  have h2 : ∑ s ∈ ({1, 3, 5, 7, 9, 11, 13, 15, 17} : Finset ℕ), tc_T2 3 13 241 s = -451 := by
    simp [two_color_table_value_3_13_241_part_one, two_color_table_value_3_13_241_part_three, two_color_table_value_3_13_241_parts_five_seven.1,
      two_color_table_value_3_13_241_parts_five_seven.2, two_color_table_value_3_13_241_parts_nine_to_seventeen.1, two_color_table_value_3_13_241_parts_nine_to_seventeen.2.1, two_color_table_value_3_13_241_parts_nine_to_seventeen.2.2.1,
      two_color_table_value_3_13_241_parts_nine_to_seventeen.2.2.2.1, two_color_table_value_3_13_241_parts_nine_to_seventeen.2.2.2.2]
  rw [two_color_c_prime_eq_smallest_part_table_sum 3 13 241 (by norm_num), ← Finset.sum_filter, hfilter, h2] at h1
  norm_num at h1
