import AFTD.Prelude

/-!
# difference_set_prime_not_dvd_card_pos

Topic: combinatorics   Node: e5902d2125f9

Provenance: helper lemma. arXiv:2612.07668 Theorem 12 proof

Let p and ℓ be distinct primes, b ≥ 1, t = ℓ^b, 1 ≤ m, Q = t^2, M = ∑_{i=0}^{m-1} Q^i, and v = p^r * (t + 1) * M. Then ℓ does not divide v.
-/

open scoped BigOperators in
/-- The prime ℓ does not divide the group order v in the difference set parameter family when m ≥ 1. -/
theorem difference_set_prime_not_dvd_card_pos
    {p r ℓ b m t Q M v : ℕ}
    (hp : Nat.Prime p)
    (hℓ : Nat.Prime ℓ)
    (hb : 1 ≤ b)
    (ht_pow : t = ℓ ^ b)
    (hp_ne : p ≠ ℓ)
    (hm : 1 ≤ m)
    (hQ : Q = t ^ 2)
    (hM : M = ∑ i ∈ Finset.range m, Q ^ i)
    (hv : v = p ^ r * (t + 1) * M) :
    ¬ ℓ ∣ v := by
  intro hdvd
  rw [hv] at hdvd
  rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h1 | hM_dvd
  · rcases (Nat.Prime.dvd_mul hℓ).mp h1 with hpr | ht1
    · have h_dvd_p : ℓ ∣ p := Nat.Prime.dvd_of_dvd_pow hℓ hpr
      have hp_eq : ℓ = p := by
        rcases (Nat.dvd_prime hp).mp h_dvd_p with rfl | rfl
        · exfalso; exact Nat.Prime.ne_one hℓ rfl
        · rfl
      exact hp_ne hp_eq.symm
    · have ht_dvd : ℓ ∣ t := by
        rw [ht_pow]
        exact dvd_pow_self ℓ (by omega)
      have h1 : ℓ ∣ 1 := (Nat.dvd_add_right ht_dvd).mp ht1
      have : ℓ = 1 := Nat.dvd_one.mp h1
      exact Nat.Prime.ne_one hℓ this
  · have hQ_dvd : ℓ ∣ Q := by
      subst ht_pow hQ
      exact dvd_trans (dvd_pow_self ℓ (by omega)) (dvd_pow_self _ (by omega))
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hM_eq : M = 1 + Q * ∑ i ∈ Finset.range k, Q ^ i := by
      rw [hM, Finset.sum_range_succ']
      simp only [pow_zero, pow_succ', Finset.mul_sum, add_comm]
    rw [hM_eq] at hM_dvd
    have h_prod : ℓ ∣ Q * ∑ i ∈ Finset.range k, Q ^ i := dvd_mul_of_dvd_left hQ_dvd _
    have h1 : ℓ ∣ 1 := (Nat.dvd_add_left h_prod).mp hM_dvd
    have : ℓ = 1 := Nat.dvd_one.mp h1
    exact Nat.Prime.ne_one hℓ this
