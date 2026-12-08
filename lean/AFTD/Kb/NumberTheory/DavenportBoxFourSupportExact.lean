import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.NumberTheory.DavenportBoxFourSupportStrictBound
import AFTD.Kb.NumberTheory.DavenportBoxFourSupportNearExtremal

/-!
# davenport_box_four_support_exact

Topic: elementary_number_theory   Node: 1e2afacb2471

Provenance: original. Related work: arXiv:2610.16562, Theorem 1 and Conjecture 1

For every natural radius m≥2, consider the set of natural numbers n for which some minimal zero-sum multiset of integer pairs has cardinality n counting repetitions, all terms in int_box_two m, and exactly four distinct terms. The natural number 4m²−nat_least_prime_not_dvd m−1 is the greatest element of this set: it is attained and every member is at most this number. Here nat_least_prime_not_dvd m is the least prime not dividing m.
-/

theorem davenport_box_four_support_exact (m : ℕ) (hm : 2 ≤ m) :
    IsGreatest {n : ℕ | ∃ s : Multiset (ℤ × ℤ), multiset_is_minimal_zero_sum s ∧
      (∀ v∈s, v∈int_box_two m) ∧ s.toFinset.card=4 ∧ s.card=n}
      (4*m^2-nat_least_prime_not_dvd m-1) := by
  refine ⟨davenport_box_four_support_near_extremal m hm,?_⟩
  rintro n ⟨s,hs,hbox,hcard,rfl⟩
  exact davenport_box_four_support_strict_bound m hm s hs hbox hcard
