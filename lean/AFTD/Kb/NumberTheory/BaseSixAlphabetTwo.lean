import AFTD.Prelude

/-!
# base_six_alphabet_two

Topic: elementary_number_theory   Node: 957c89dee057

Provenance: formalization of a published result. Source: arXiv:2612.17578 Section 2

The alphabet base_six_alphabet_two is defined as the set of natural numbers {1, 2, 4, 5}, of type Set ℕ.
-/

/-- The alphabet A2 = {1, 2, 4, 5} of allowed base-six digits for even products, as a Set ℕ. -/
def base_six_alphabet_two : Set ℕ := {1, 2, 4, 5}
