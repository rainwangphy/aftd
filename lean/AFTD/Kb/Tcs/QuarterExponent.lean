import AFTD.Prelude

/-!
# quarter_exponent

Topic: information   Node: 0e8f62d04d30

Provenance: helper lemma. arXiv:2612.47844 Section 1

For all natural numbers n and N, if 2 ≤ n and 4 ∣ N, then ((8 * n - 5) * N) / 4 = (2 * n - 2) * N + 3 * (N / 4) using natural number arithmetic.
-/

/-- Exponent comparison identity for block-preserving permutation codes when n ≥ 2 (arXiv:2612.47844 Section 1). -/
theorem quarter_exponent (n : ℕ) (hn : 2 ≤ n) (N : ℕ) (hN : 4 ∣ N) :
    (8 * n - 5) * N / 4 = (2 * n - 2) * N + 3 * (N / 4) := by
  rcases hN with ⟨k, rfl⟩
  have h1 : (8 * n - 5) * (4 * k) = 4 * ((8 * n - 5) * k) := by ring
  rw [h1, Nat.mul_div_cancel_left _ (by decide)]
  have h2 : 4 * k / 4 = k := Nat.mul_div_cancel_left k (by decide)
  rw [h2]
  have h3 : 8 * n - 5 = (2 * n - 2) * 4 + 3 := by omega
  rw [h3]
  ring
