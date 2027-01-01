import AFTD.Prelude

/-!
# prime_row_unique_multiplier

Topic: graphs   Node: 7b173c63e300

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

If p and q are prime, x and y are positive and each prime divisor of x is at most p and each of y at most q, the equality p·x = q·y forces p=q and x=y.
-/

theorem prime_row_unique_multiplier {p q x y : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hx : 0 < x) (hy : 0 < y)
    (sx : ∀ t ∈ x.primeFactors, t ≤ p) (sy : ∀ t ∈ y.primeFactors, t ≤ q)
    (he : p*x = q*y) : p = q ∧ x = y := by
  have hle {a b t : ℕ} (ha : a.Prime) (hb : b.Prime) (ht : 0 < t)
      (hs : ∀ r ∈ t.primeFactors, r ≤ b) (hd : a ∣ b*t) : a ≤ b := by
    rcases ha.dvd_mul.mp hd with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ha hb).mp h)
    exact hs a (ha.mem_primeFactors h ht.ne')
  have hh := le_antisymm (hle hp hq hy sy (he ▸ dvd_mul_right p x))
    (hle hq hp hx sx (he.symm ▸ dvd_mul_right q y))
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos he⟩
