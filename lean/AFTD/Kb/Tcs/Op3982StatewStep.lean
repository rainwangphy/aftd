import AFTD.Prelude

/-!
# op_3982_statewStep

Topic: combinatorics   Node: f8060b7326a9

Provenance: helper lemma. step towards op_3982_multiple_sign_changes

One step of the transfer map: appending a letter c (weight 29 for true, 47 for false) to a word whose last 5 letters code to s, shifting the 5-letter state to (2s + c) mod 32 and the score difference to d − (1 if the last 6 letters spell B = 100010, −1 if they spell A = 001100, else 0).
-/

/-- Transfer step: append one letter, update the 5-letter state and the score difference. -/
def op_3982_statewStep (f : Fin 32 → ℤ → ℤ) : Fin 32 → ℤ → ℤ := fun s' d => ∑ c : Bool, ∑ s : Fin 32,
    if (2 * s.val + (if c then 1 else 0)) % 32 = s'.val
    then (if c then (29 : ℤ) else 47) *
         f s (d - (if 2 * s.val + (if c then 1 else 0) = 34 then (1 : ℤ)
                  else if 2 * s.val + (if c then 1 else 0) = 12 then -1 else 0))
    else 0
