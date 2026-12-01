import AFTD.Prelude

/-!
# op1525_odd_degree_below_middle_of_block_count

Topic: combinatorics   Node: 7879e8c40d12

Provenance: helper lemma. arXiv:2611.13901, Section 4

If n is at least 13, s times r is at most n, and the odd natural number k is at most both s and r, then four times k is strictly less than n.
-/

theorem op1525_odd_degree_below_middle_of_block_count
    (n s r k : ℕ) (hn : 13 ≤ n) (hcount : s * r ≤ n)
    (hks : k ≤ s) (hkr : k ≤ r) (hodd : Odd k) : 4 * k < n := by
  have hsq : k * k ≤ n := le_trans (Nat.mul_le_mul hks hkr) hcount
  obtain ⟨t, ht⟩ := hodd
  by_cases hsmall : k ≤ 3
  · omega
  · have hk : 5 ≤ k := by omega
    have hmul : 5 * k ≤ k * k := Nat.mul_le_mul_right k hk
    omega
