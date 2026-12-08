import AFTD.Prelude

/-!
# prime_not_dvd_pred_of_lt

Topic: combinatorics   Node: 61015426e4cd

Provenance: helper lemma. arXiv:2612.07668 Theorem 12 proof

If ℓ is prime, 1 ≤ t, and ℓ ≤ t, then (t + 1 : ℤ) does not divide (ℓ - 1 : ℤ).
-/

/-- Divisibility obstruction for multipliers: t + 1 cannot divide ℓ - 1 when ℓ ≤ t. -/
theorem prime_not_dvd_pred_of_lt
    {ℓ t : ℕ}
    (hℓ : Nat.Prime ℓ)
    (hb : 1 ≤ t)
    (hℓt : ℓ ≤ t) :
    ¬ ((t + 1 : ℤ) ∣ (ℓ - 1 : ℤ)) := by
  have _ := hb
  intro h
  have : 2 ≤ ℓ := hℓ.two_le
  have hpos : 0 < (ℓ - 1 : ℤ) := by omega
  have hle := Int.le_of_dvd hpos h
  omega
