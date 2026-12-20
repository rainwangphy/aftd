import AFTD.Prelude

/-!
# op_3982_statewInit

Topic: combinatorics   Node: e7e95ca1e8ec

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

Initial transfer state: the weight of the 5-letter suffix s at score difference d. Nonzero only at d = 0, where it is 29^(number of true letters in s) * 47^(number of false letters in s).
-/

/-- Initial state of the transfer map: weight of a 5-letter prefix by letter counts, concentrated at score 0. -/
def op_3982_statewInit (s : Fin 32) (d : ℤ) : ℤ := if d = 0 then
    (29 : ℤ) ^ (s.val % 2 + (s.val / 2) % 2 + (s.val / 4) % 2 + (s.val / 8) % 2 + (s.val / 16) % 2) *
      47 ^ (5 - (s.val % 2 + (s.val / 2) % 2 + (s.val / 4) % 2 + (s.val / 8) % 2 + (s.val / 16) % 2))
  else 0
