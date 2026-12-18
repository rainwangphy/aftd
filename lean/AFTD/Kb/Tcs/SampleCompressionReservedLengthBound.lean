import AFTD.Prelude

/-!
# sample_compression_reserved_length_bound

Topic: learning   Node: e448014e4f71

Provenance: helper lemma. arXiv:2612.25653 Proposition 11 -- Length-Sensitive Sample Compression for Finite VC Classes

For any nonnegative integers k and b, the twice reserved length 2M satisfies 2M ≤ 9k + 3b + 3, where M = 2 * ⌈3(3k+b)/4⌉.
-/

/-- Twice the reserved length M = 2⌈3(3k+b)/4⌉ satisfies 2M ≤ 9k + 3b + 3. -/
lemma sample_compression_reserved_length_bound (k b : ℕ) :
    2 * (2 * ((3 * (3 * k + b)) ⌈/⌉ 4)) ≤ 9 * k + 3 * b + 3 := by
  rw [Nat.ceilDiv_eq_add_pred_div]
  omega
