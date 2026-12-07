import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.NatLeastPrimeNotDvd
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# nat_least_prime_not_dvd_spec_and_bounds

Topic: elementary_number_theory   Node: 2fb35f679bba

Provenance: helper lemma. step towards davenport_box_minimal_zero_sum_card_le_of_support_three

For m ≥ 2 the number q(m) is prime, does not divide m, and satisfies q(m) ≤ 2m and q(m) ≤ m squared.
-/

/-- q(m) is prime, does not divide m, and is at most 2m and at most m^2. -/
theorem nat_least_prime_not_dvd_spec_and_bounds (m : ℕ) (hm : 2 ≤ m) :
    Nat.Prime (nat_least_prime_not_dvd m) ∧ ¬ (nat_least_prime_not_dvd m) ∣ m ∧
      nat_least_prime_not_dvd m ≤ 2 * m ∧ nat_least_prime_not_dvd m ≤ m^2 := by
  obtain ⟨p,hp,hpm,hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hnot : ¬ p ∣ m := Nat.not_dvd_of_pos_of_lt (by omega) hpm
  have hnonempty : {q : ℕ | q.Prime ∧ ¬q ∣ m}.Nonempty := ⟨p,hp,hnot⟩
  have hq : (nat_least_prime_not_dvd m).Prime ∧ ¬nat_least_prime_not_dvd m ∣ m := by
    exact Nat.sInf_mem hnonempty
  have hqp : nat_least_prime_not_dvd m ≤ p := by
    exact Nat.sInf_le (show p ∈ {q : ℕ | q.Prime ∧ ¬q ∣ m} from ⟨hp,hnot⟩)
  refine ⟨hq.1,hq.2,by omega,?_⟩
  nlinarith
