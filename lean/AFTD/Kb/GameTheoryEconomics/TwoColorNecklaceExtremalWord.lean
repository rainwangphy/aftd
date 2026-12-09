import AFTD.Prelude

/-!
# two_color_necklace_extremal_word

Topic: fair_division   Node: cdce28efb6d2

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

The boolean sequence on Fin (2 * t + 6) corresponding to the two-color word b a a b^t a a a b^{t-3} a a a with b = true and a = false: index 0 is true, indices 1 to 2 are false, indices 3 to 2 + t are true, indices 3 + t to 5 + t are false, indices 6 + t to 2 + 2 * t are true, and indices 3 + 2 * t to 5 + 2 * t are false.
-/

/-- The open two-color necklace word N_t = b a a b^t a a a b^{t-3} a a a of length 2t + 6 for t >= 4. -/
def two_color_necklace_extremal_word (t : ℕ) (i : Fin (2 * t + 6)) : Bool :=
  if i.val = 0 then true
  else if i.val < 3 then false
  else if i.val < 3 + t then true
  else if i.val < 6 + t then false
  else if i.val < 3 + 2 * t then true
  else false
