import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorPartition
import AFTD.Kb.Tcs.TwoColorCSet
import AFTD.Kb.Tcs.TwoColorCPrime
import AFTD.Kb.Tcs.TwoColorCPrimeEqSmallestPartTableSum

/-!
# two_color_c_prime_self

Topic: combinatorics   Node: 90a374f5424b

Provenance: helper lemma. arXiv:2612.10649, Section 1

For all positive integers k and m, the signed count C'(k, m, m) equals 1.
-/

/-- For any k >= 1 and m >= 1, the signed count C'(k, m, m) equals 1. -/
theorem two_color_c_prime_self (k m : ℕ) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    two_color_c_prime k m m = 1 := by
  rw [two_color_c_prime_eq_smallest_part_table_sum k m m hm]
  have h1_mem : 1 ∈ Finset.range (m + 1) := by
    rw [Finset.mem_range]
    omega
  have h_single : ∑ s ∈ Finset.range (m + 1), (if s % 2 = 1 ∧ s * m ≤ m then tc_T2 k m m s else 0) =
      if 1 % 2 = 1 ∧ 1 * m ≤ m then tc_T2 k m m 1 else 0 := by
    apply Finset.sum_eq_single 1
    · intro s hs hne
      have : ¬ (s % 2 = 1 ∧ s * m ≤ m) := by
        intro ⟨hodd, hle⟩
        have hs0 : s ≠ 0 := by
          rintro rfl
          revert hodd
          decide
        have : 2 ≤ s := by omega
        have : 2 * m ≤ s * m := Nat.mul_le_mul_right m this
        omega
      rw [if_neg this]
    · intro hnot
      exact False.elim (hnot h1_mem)
  rw [h_single]
  have h_cond : 1 % 2 = 1 ∧ 1 * m ≤ m := by
    constructor
    · rfl
    · omega
  rw [if_pos h_cond]
  dsimp [tc_T2]
  have : m - 1 * m = 0 := by omega
  rw [this]
  rfl
