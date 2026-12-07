import AFTD.Prelude
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvdSpecAndBounds
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd

/-!
# nat_least_prime_not_dvd_lt_twice

Topic: elementary_number_theory   Node: 06bd29fef444

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (supporting arithmetic)

For m at least two, the least prime not dividing m is strictly smaller than 2m.
-/

theorem nat_least_prime_not_dvd_lt_twice (m : ℕ) (hm : 2 ≤ m) :
    nat_least_prime_not_dvd m < 2*m := by
  obtain ⟨hq,hnot,hbound,_⟩ := nat_least_prime_not_dvd_spec_and_bounds m hm
  by_contra! h
  have heq : nat_least_prime_not_dvd m=2*m := by omega
  have hd : nat_least_prime_not_dvd m ∣ 2*m := by rw [←heq]
  rcases (Nat.Prime.dvd_mul hq).mp hd with htwo | hdiv
  · have hh := Nat.le_of_dvd (by omega : 0<2) htwo
    omega
  · exact hnot hdiv
