import AFTD.Prelude
import AFTD.Kb.Tcs.EvenStrings

/-!
# magic_rectangle_even_strings_three_card

Topic: quantum   Node: b2d6cafae2e7

Provenance: formalization of a published result. Source: arXiv:2612.01489, Sec. 2

For n = 3, there are exactly 4 even sign strings in (ZMod 2)^3.
-/

/-- For n = 3, there are exactly 4 even sign strings of length 3. -/
theorem magic_rectangle_even_strings_three_card :
    (even_strings 3).card = 4 := rfl
