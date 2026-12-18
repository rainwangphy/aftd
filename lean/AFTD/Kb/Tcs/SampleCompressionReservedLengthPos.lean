import AFTD.Prelude

/-!
# sample_compression_reserved_length_pos

Topic: learning   Node: 00673d2ddeb5

Provenance: helper lemma. arXiv:2612.25653 Proposition 11 -- Length-Sensitive Sample Compression for Finite VC Classes

For any nonnegative integers k and b with k + b > 0, the reserved length M = 2 * ⌈3(3k+b)/4⌉ is strictly positive.
-/

/-- The reserved length M = 2⌈3(3k+b)/4⌉ is strictly positive when k + b > 0. -/
lemma sample_compression_reserved_length_pos (k b : ℕ) (h : 0 < k + b) :
    0 < 2 * ((3 * (3 * k + b)) ⌈/⌉ 4) := by
  have hpos : 0 < 3 * (3 * k + b) := by
    have : 0 < 3 * k + b := by omega
    positivity
  have hceil : 0 < (3 * (3 * k + b)) ⌈/⌉ 4 := by
    by_contra hnot
    have hzero : (3 * (3 * k + b)) ⌈/⌉ 4 = 0 := by omega
    have hle := le_smul_ceilDiv (a := (4 : ℕ)) (b := 3 * (3 * k + b)) (by norm_num)
    simp [hzero] at hle
    omega
  omega
