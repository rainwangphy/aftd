import AFTD.Prelude

/-!
# caccetta_haggkvist_arithmetic_contradiction

Topic: graphs   Node: 855d9781fa49

Provenance: helper lemma. arXiv:2612.20914 Lemma 8

For any positive integers a, b and c ∈ (0, 1) satisfying (1 - c)^a + (1 - c)^b ≤ 1, and any integer n ≥ 1, the strict inequality n - 1 < n * (2 - (1 - c)^a - (1 - c)^b) holds.
-/

/-- Arithmetic contradiction step in the proof of Lemma 8: n - 1 < n * (2 - (1-c)^a - (1-c)^b). -/
theorem caccetta_haggkvist_arithmetic_contradiction
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1)
    (hc : (1 - c) ^ a + (1 - c) ^ b ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ) < (n : ℝ) * (2 - (1 - c) ^ a - (1 - c) ^ b) := by
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hfactor : (1 : ℝ) ≤ 2 - (1 - c) ^ a - (1 - c) ^ b := by linarith
  have hmul : (n : ℝ) ≤ (n : ℝ) * (2 - (1 - c) ^ a - (1 - c) ^ b) := by
    calc (n : ℝ) = (n : ℝ) * 1 := by ring
      _ ≤ (n : ℝ) * (2 - (1 - c) ^ a - (1 - c) ^ b) :=
        mul_le_mul_of_nonneg_left hfactor hnR
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hsub]
  linarith
