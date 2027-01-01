import AFTD.Prelude

/-!
# odd_prime_count_strict

Topic: graphs   Node: 8ac49af189f5

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Estimates to fit prime groups into input capacities.

For every odd prime r, twice the number of primes strictly below r is less than r.
-/

theorem odd_prime_count_strict {r : ℕ} (hr : r.Prime) (hodd : 2 < r) :
    2 * ((Nat.primesLE r).erase r).card < r := by
  have oddR := hr.mod_two_eq_one_iff_ne_two.mpr hodd.ne'
  let f : ℕ → ℕ := fun p => if p = 2 then 0 else p / 2
  let g : ℕ → ℕ := fun u => if u = 0 then 2 else 2*u + 1
  have spec (p : ℕ) (hp : p ∈ (Nat.primesLE r).erase r) :
      f p < r / 2 ∧ g (f p) = p := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hp
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp h
    by_cases he : p = 2
    · subst p
      exact ⟨show 0 < r / 2 by omega, rfl⟩
    · have oddP := prime.mod_two_eq_one_iff_ne_two.mpr he
      have low := prime.two_le
      have nz : p / 2 ≠ 0 := by omega
      simp only [f,g,if_neg he,if_neg nz]
      omega
  have hcard : ((Nat.primesLE r).erase r).card ≤ (Finset.range (r / 2)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      exact Finset.mem_range.mpr (spec p hp).1
    · intro p hp q hq heq
      exact (spec p hp).2.symm.trans ((congrArg g heq).trans (spec q hq).2)
  rw [Finset.card_range] at hcard
  omega
