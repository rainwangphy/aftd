import AFTD.Prelude

/-!
# difference_set_prime_ne_param_prime

Topic: combinatorics   Node: d77ce6212968

Provenance: helper lemma. arXiv:2612.07668 Theorem 12 proof

Let p be an odd prime and r ≥ 2. If ℓ is a prime, b ≥ 1, t = ℓ^b, and t * (p - 1) = p^r - 1, then p ≠ ℓ.
-/

/-- The primes p and ℓ are distinct under the difference set parameter relations. -/
theorem difference_set_prime_ne_param_prime
    {p r ℓ b t : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p)
    (hr : 2 ≤ r)
    (hℓ : Nat.Prime ℓ)
    (hb : 1 ≤ b)
    (ht_pow : t = ℓ ^ b)
    (ht_geom : t * (p - 1) = p ^ r - 1) :
    p ≠ ℓ := by
  intro h
  subst h
  subst ht_pow
  have hp_dvd_pow : p ∣ p ^ b := dvd_pow_self p (by omega)
  have hp_dvd_lhs : p ∣ p ^ b * (p - 1) := dvd_mul_of_dvd_left hp_dvd_pow (p - 1)
  rw [ht_geom] at hp_dvd_lhs
  have hpr : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hsub : p ∣ p ^ r - (p ^ r - 1) := Nat.dvd_sub hpr hp_dvd_lhs
  have hpow : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
  have heq : p ^ r - (p ^ r - 1) = 1 := by omega
  rw [heq] at hsub
  exact Nat.Prime.not_dvd_one hp hsub
