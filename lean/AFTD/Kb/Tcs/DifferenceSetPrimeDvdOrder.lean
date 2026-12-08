import AFTD.Prelude

/-!
# difference_set_prime_dvd_order

Topic: combinatorics   Node: 892090b4c952

Provenance: helper lemma. arXiv:2612.07668 Theorem 12 proof

Let b ≥ 1, m ≥ 2, t = ℓ^b, Q = t^2, K = Q^(m - 1), and n = p^(2r - 2) * K. Then ℓ divides n.
-/

/-- The prime ℓ divides the order n in the difference set parameter family. -/
theorem difference_set_prime_dvd_order
    {p r ℓ b m t Q K n : ℕ}
    (hb : 1 ≤ b)
    (ht_pow : t = ℓ ^ b)
    (hm : 2 ≤ m)
    (hQ : Q = t ^ 2)
    (hK : K = Q ^ (m - 1))
    (hn : n = p ^ (2 * r - 2) * K) :
    ℓ ∣ n := by
  subst ht_pow
  subst hQ
  subst hK
  subst hn
  have hpos : 1 ≤ b * (2 * (m - 1)) := Nat.mul_pos (by omega) (by omega)
  have hdvd : ℓ ∣ ((ℓ ^ b) ^ 2) ^ (m - 1) := by
    rw [← pow_mul, ← pow_mul]
    simpa using pow_dvd_pow ℓ hpos
  exact dvd_mul_of_dvd_right hdvd _
