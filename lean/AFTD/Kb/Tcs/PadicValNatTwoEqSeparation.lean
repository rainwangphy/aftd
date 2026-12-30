import AFTD.Prelude

/-!
# padicValNat_two_eq_separation

Topic: combinatorics   Node: f5dcce9f3565

Provenance: helper lemma. arXiv:2612.45509 Corollary 4.1 proof

For any positive integers s1 < s2 having the same 2-adic valuation j, their difference s2 - s1 is at least 2^(j + 1).
-/

/-- Two positive integers with the same 2-adic valuation j differ by at least 2^(j + 1). -/
theorem padicValNat_two_eq_separation {s1 s2 j : ℕ} (hs1 : 1 ≤ s1) (hs : s1 < s2) (h1 : padicValNat 2 s1 = j) (h2 : padicValNat 2 s2 = j) : 2 ^ (j + 1) ≤ s2 - s1 := by
  have hs1n : s1 ≠ 0 := by omega
  have hs2n : s2 ≠ 0 := by omega
  let a := s1.divMaxPow 2
  let b := s2.divMaxPow 2
  have hsa : 2 ^ j * a = s1 := by
    dsimp [a]
    rw [← h1]
    exact Nat.pow_padicValNat_mul_divMaxPow 2 s1
  have hsb : 2 ^ j * b = s2 := by
    dsimp [b]
    rw [← h2]
    exact Nat.pow_padicValNat_mul_divMaxPow 2 s2
  have haodd : Odd a := by
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd]
    dsimp [a]
    exact Nat.not_dvd_divMaxPow (by norm_num) hs1n
  have hbodd : Odd b := by
    apply Nat.not_even_iff_odd.mp
    rw [even_iff_two_dvd]
    dsimp [b]
    exact Nat.not_dvd_divMaxPow (by norm_num) hs2n
  have hab : a < b := by
    apply (Nat.mul_lt_mul_left (show 0 < 2 ^ j by positivity)).mp
    rwa [hsa, hsb]
  rw [odd_iff_exists_bit1] at haodd hbodd
  obtain ⟨x, hx⟩ := haodd
  obtain ⟨y, hy⟩ := hbodd
  have hxy : x < y := by omega
  have h2ba : 2 ≤ b - a := by omega
  calc
    2 ^ (j + 1) = 2 ^ j * 2 := by rw [pow_succ]
    _ ≤ 2 ^ j * (b - a) := Nat.mul_le_mul_left _ h2ba
    _ = 2 ^ j * b - 2 ^ j * a := by rw [Nat.mul_sub_left_distrib]
    _ = s2 - s1 := by rw [hsb, hsa]
