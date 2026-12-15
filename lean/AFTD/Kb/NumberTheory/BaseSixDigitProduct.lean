import AFTD.Prelude

/-!
# base_six_digit_product

Topic: elementary_number_theory   Node: 38a31eb3ad22

Provenance: formalization of a published result. Source: arXiv:2612.17578 Section 2

The base-six digit product f_6(n) is 0 if n = 0, and the product of the base-six digits of n otherwise.
-/

/-- Base-six digit product f_6(n), defined as 0 for n = 0 and the product of base-six digits for n > 0. -/
def base_six_digit_product (n : ℕ) : ℕ := if n = 0 then 0 else (Nat.digits 6 n).prod
