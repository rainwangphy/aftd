import AFTD.Prelude

/-!
# op_3982_packWt

Topic: combinatorics   Node: 0bed07fbed8d

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Weight of the 5-letter state s: 29^(number of 1-bits) * 47^(number of 0-bits).
-/

/-- Weight of a 5-bit state by its number of true letters. -/
def op_3982_packWt (s : ℕ) : ℕ := (29 ^ (s % 2 + (s / 2) % 2 + (s / 4) % 2 + (s / 8) % 2 + (s / 16) % 2)) *
    (47 ^ (5 - (s % 2 + (s / 2) % 2 + (s / 4) % 2 + (s / 8) % 2 + (s / 16) % 2)))
