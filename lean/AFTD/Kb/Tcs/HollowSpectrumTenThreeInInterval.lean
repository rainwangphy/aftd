import AFTD.Prelude
import AFTD.Kb.Tcs.HollowPrimeSpectrum
import AFTD.Kb.Tcs.IsPHollow

/-!
# hollow_spectrum_ten_three_in_interval

Topic: combinatorics   Node: 34e5e6c7661a

Provenance: formalization of a published result. Source: arXiv:2612.26343, Sec. 6

If no prime strictly less than 59 belongs to S_{10,3} and every prime in S_{10,3} is at most 8451880991, then every prime p in S_{10,3} satisfies 59 ≤ p and p ≤ 8451880991.
-/

/-- Any possible prime in S_{10,3} must lie in the interval [59, 8451880991]. -/
theorem hollow_spectrum_ten_three_in_interval (p : ℕ) (hp : p ∈ hollow_prime_spectrum 10 3) (h_small : ∀ q, Nat.Prime q → q < 59 → q ∉ hollow_prime_spectrum 10 3) (h_large : ∀ q, q ∈ hollow_prime_spectrum 10 3 → q ≤ 8451880991) : 59 ≤ p ∧ p ≤ 8451880991 := by
  constructor
  · by_contra h
    have hp59 : p < 59 := Nat.lt_of_not_le h
    exact h_small p hp.1 hp59 hp
  · exact h_large p hp
