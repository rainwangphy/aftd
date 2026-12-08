import AFTD.Prelude

/-!
# not_difference_set_prime_not_dvd_card

Topic: combinatorics   Node: 7219e50f9693

Provenance: original. Related work: refutes `difference_set_prime_not_dvd_card`

The statement `difference_set_prime_not_dvd_card` is false: The statement does not assume m ≥ 1. When m = 0, the sum M is empty, so M = 0 and v = 0. Every prime divides 0, so ℓ ∣ v holds, contradicting ¬(ℓ ∣ v). Specifically, taking p = 2, r = 0, ℓ = 3, b = 1, m = 0, t = 3, Q = 9, M = 0, v = 0 satisfies all hypotheses, but 3 ∣ 0 holds.
-/

open scoped BigOperators in
theorem not_difference_set_prime_not_dvd_card : ¬ (∀ {p r ℓ b m t Q M v : ℕ}
    (hp : Nat.Prime p)
    (hℓ : Nat.Prime ℓ)
    (hb : 1 ≤ b)
    (ht_pow : t = ℓ ^ b)
    (hp_ne : p ≠ ℓ)
    (hQ : Q = t ^ 2)
    (hM : M = ∑ i ∈ Finset.range m, Q ^ i)
    (hv : v = p ^ r * (t + 1) * M), ¬ ℓ ∣ v) := by
  intro h
  have hfalse := @h 2 0 3 1 0 3 9 0 0 Nat.prime_two Nat.prime_three (le_refl 1) rfl (by decide) rfl rfl rfl
  exact hfalse (dvd_zero 3)
