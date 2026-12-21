import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# is_singer_difference_set

Topic: combinatorics   Node: 33fdc71dd2c2

Provenance: formalization of a published result. Source: arXiv:2612.23273 Definition 4.3

A subset D of the cyclic group ZMod (q^2 + q + 1) is a Singer difference set of order q + 1 if it is a difference set with parameters (q^2 + q + 1, q + 1, 1).
-/

/-- A Singer difference set of order q + 1 in ZMod (q^2 + q + 1) is a difference set with parameters (q^2 + q + 1, q + 1, 1). -/
def is_singer_difference_set (q : ℕ) (D : Finset (ZMod (q ^ 2 + q + 1))) : Prop := is_difference_set D (q ^ 2 + q + 1) (q + 1) 1
