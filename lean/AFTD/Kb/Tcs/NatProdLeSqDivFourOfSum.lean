import AFTD.Prelude

/-!
# nat_prod_le_sq_div_four_of_sum

Topic: combinatorics   Node: e5b77fa9e06d

Provenance: helper lemma. arXiv:2612.05172, proof of Theorem 1.1

For natural numbers w and n with 1 ≤ w and w ≤ n, the product (w - 1) * (n - w) is at most (n - 1)^2 / 4.
-/

/-- Arithmetic bound maximizing the product of two natural numbers summing to n - 1. -/
lemma nat_prod_le_sq_div_four_of_sum {w n : ℕ} (hw : 1 ≤ w) (hwn : w ≤ n) :
    (w - 1) * (n - w) ≤ (n - 1) ^ 2 / 4 := by
  have h_sum : (w - 1) + (n - w) = n - 1 := by omega
  have h_mul : 4 * ((w - 1) * (n - w)) ≤ (n - 1) ^ 2 := by
    calc
      4 * ((w - 1) * (n - w)) = 4 * (w - 1) * (n - w) := by ring
      _ ≤ ((w - 1) + (n - w)) ^ 2 := four_mul_le_sq_add (w - 1) (n - w)
      _ = (n - 1) ^ 2 := by rw [h_sum]
  have h_div := Nat.div_le_div_right h_mul (c := 4)
  rwa [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h_div
