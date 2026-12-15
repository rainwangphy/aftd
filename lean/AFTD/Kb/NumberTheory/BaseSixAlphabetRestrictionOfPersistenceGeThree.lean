import AFTD.Prelude
import AFTD.Kb.NumberTheory.BaseSixAlphabetTwo
import AFTD.Kb.NumberTheory.BaseSixAlphabetThree
import AFTD.Kb.NumberTheory.BaseSixPersistence
import AFTD.Kb.NumberTheory.BaseSixDigitProductZeroOfZeroDigit
import AFTD.Kb.NumberTheory.BaseSixPersistenceLeTwoOfDvdSix
import AFTD.Kb.NumberTheory.BaseSixDigitProduct

/-!
# base_six_alphabet_restriction_of_persistence_ge_three

Topic: elementary_number_theory   Node: bc37f703b524

Provenance: formalization of a published result. Source: arXiv:2612.17578 Lemma 2.3 -- Finite bounds and restricted digit products for multiplicative persistence in base six

If a natural number n has base-six multiplicative persistence at least 3, then either all base-six digits of n belong to base_six_alphabet_two = {1, 2, 4, 5}, or all base-six digits of n belong to base_six_alphabet_three = {1, 3, 5}.
-/

/-- Base-six alphabet restriction: if P_6(n) ≥ 3, all base-six digits of n belong to A2 = {1, 2, 4, 5} or all belong to A3 = {1, 3, 5}. -/
theorem base_six_alphabet_restriction_of_persistence_ge_three (n : ℕ)
    (h : base_six_persistence n ≥ 3) :
    (∀ d ∈ Nat.digits 6 n, d ∈ base_six_alphabet_two) ∨
    (∀ d ∈ Nat.digits 6 n, d ∈ base_six_alphabet_three) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hle : base_six_persistence 0 ≤ 2 := by
      apply base_six_persistence_le_two_of_dvd_six
      change 6 ∣ 0
      exact dvd_zero 6
    omega
  have hnot6 : ¬ (6 ∣ base_six_digit_product n) := by
    intro hdvd
    have := base_six_persistence_le_two_of_dvd_six n hdvd
    omega
  have hno0 : 0 ∉ Nat.digits 6 n := by
    intro h0
    have hz := base_six_digit_product_zero_of_zero_digit n h0
    apply hnot6
    rw [hz]
    exact dvd_zero 6
  have h_excl : ¬ (3 ∈ Nat.digits 6 n ∧ (2 ∈ Nat.digits 6 n ∨ 4 ∈ Nat.digits 6 n)) := by
    rintro ⟨h3, h2 | h4⟩
    · have hprod : base_six_digit_product n = (Nat.digits 6 n).prod := by
        unfold base_six_digit_product; split <;> [contradiction; rfl]
      have hd3 : 3 ∣ (Nat.digits 6 n).prod := List.dvd_prod h3
      have hd2 : 2 ∣ (Nat.digits 6 n).prod := List.dvd_prod h2
      have hd6 : 6 ∣ (Nat.digits 6 n).prod := by
        have hc : Nat.Coprime 2 3 := by decide
        exact hc.mul_dvd_of_dvd_of_dvd hd2 hd3
      apply hnot6
      rwa [hprod]
    · have hprod : base_six_digit_product n = (Nat.digits 6 n).prod := by
        unfold base_six_digit_product; split <;> [contradiction; rfl]
      have hd3 : 3 ∣ (Nat.digits 6 n).prod := List.dvd_prod h3
      have hd4 : 4 ∣ (Nat.digits 6 n).prod := List.dvd_prod h4
      have hd2 : 2 ∣ (Nat.digits 6 n).prod := dvd_trans (by decide : 2 ∣ 4) hd4
      have hd6 : 6 ∣ (Nat.digits 6 n).prod := by
        have hc : Nat.Coprime 2 3 := by decide
        exact hc.mul_dvd_of_dvd_of_dvd hd2 hd3
      apply hnot6
      rwa [hprod]
  by_cases h3 : 3 ∈ Nat.digits 6 n
  · right
    have h24 : ¬ (2 ∈ Nat.digits 6 n ∨ 4 ∈ Nat.digits 6 n) := fun h => h_excl ⟨h3, h⟩
    have hno2 : 2 ∉ Nat.digits 6 n := fun h => h24 (Or.inl h)
    have hno4 : 4 ∉ Nat.digits 6 n := fun h => h24 (Or.inr h)
    intro d hd
    have hlt : d < 6 := Nat.digits_lt_base (by decide) hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hno0 hd
    have hd2 : d ≠ 2 := by rintro rfl; exact hno2 hd
    have hd4 : d ≠ 4 := by rintro rfl; exact hno4 hd
    change d = 1 ∨ d = 3 ∨ d = 5
    omega
  · left
    intro d hd
    have hlt : d < 6 := Nat.digits_lt_base (by decide) hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hno0 hd
    have hd3 : d ≠ 3 := by rintro rfl; exact h3 hd
    change d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 5
    omega
