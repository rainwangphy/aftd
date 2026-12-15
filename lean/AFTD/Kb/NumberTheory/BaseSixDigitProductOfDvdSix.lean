import AFTD.Prelude
import AFTD.Kb.NumberTheory.BaseSixDigitProduct
import AFTD.Kb.NumberTheory.BaseSixDigitProductZeroOfZeroDigit

/-!
# base_six_digit_product_of_dvd_six

Topic: elementary_number_theory   Node: d8c7992b21cc

Provenance: helper lemma. arXiv:2612.17578 Proof 2.4

If a natural number m is divisible by 6, its base-six digit product is 0.
-/

/-- Any multiple of 6 has units digit 0 in base six, hence its digit product is 0. -/
theorem base_six_digit_product_of_dvd_six (m : ℕ) (hm : 6 ∣ m) :
    base_six_digit_product m = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · rfl
  · apply base_six_digit_product_zero_of_zero_digit
    have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    have hdigits := Nat.digits_def' (by decide : 1 < 6) hpos
    have hmod : m % 6 = 0 := Nat.mod_eq_zero_of_dvd hm
    rw [hdigits, hmod]
    exact List.Mem.head _
