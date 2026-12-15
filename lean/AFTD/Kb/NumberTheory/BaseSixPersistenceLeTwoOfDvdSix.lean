import AFTD.Prelude
import AFTD.Kb.NumberTheory.BaseSixDigitProduct
import AFTD.Kb.NumberTheory.BaseSixPersistence
import AFTD.Kb.NumberTheory.BaseSixDigitProductOfDvdSix

/-!
# base_six_persistence_le_two_of_dvd_six

Topic: elementary_number_theory   Node: c9bedb7c2802

Provenance: helper lemma. arXiv:2612.17578 Proof 2.4

If the base-six digit product of n is divisible by 6, then the base-six multiplicative persistence of n is at most 2.
-/

/-- If 6 divides f_6(n), then f_6^2(n) = 0 < 6, so P_6(n) ≤ 2. -/
theorem base_six_persistence_le_two_of_dvd_six (n : ℕ) (h : 6 ∣ base_six_digit_product n) :
    base_six_persistence n ≤ 2 := by
  dsimp [base_six_persistence]
  apply Nat.sInf_le
  change base_six_digit_product (base_six_digit_product n) < 6
  rw [base_six_digit_product_of_dvd_six (base_six_digit_product n) h]
  decide
