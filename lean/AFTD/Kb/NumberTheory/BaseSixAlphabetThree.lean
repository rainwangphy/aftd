import AFTD.Prelude

/-!
# base_six_alphabet_three

Topic: elementary_number_theory   Node: c70382a7c9e4

Provenance: formalization of a published result. Source: arXiv:2612.17578 Section 2

The alphabet base_six_alphabet_three is defined as the set of natural numbers {1, 3, 5}, of type Set ℕ.
-/

/-- The alphabet A3 = {1, 3, 5} of allowed base-six digits for odd products, as a Set ℕ. -/
def base_six_alphabet_three : Set ℕ := {1, 3, 5}
