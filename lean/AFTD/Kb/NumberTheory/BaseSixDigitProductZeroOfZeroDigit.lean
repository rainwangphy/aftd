import AFTD.Prelude
import AFTD.Kb.NumberTheory.BaseSixDigitProduct

/-!
# base_six_digit_product_zero_of_zero_digit

Topic: elementary_number_theory   Node: 94b357bb3946

Provenance: helper lemma. arXiv:2612.17578 Proof 2.4

If a natural number n has 0 among its base-six digits, its base-six digit product is 0.
-/

/-- A zero digit in base six forces the digit product to be zero. -/
theorem base_six_digit_product_zero_of_zero_digit (n : ℕ) (h : 0 ∈ Nat.digits 6 n) :
    base_six_digit_product n = 0 := by
  unfold base_six_digit_product
  split
  · rfl
  · exact List.prod_eq_zero h
