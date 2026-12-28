import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame

/-!
# game_045_023

Topic: combinatorial_games   Node: c9290afbab74

Provenance: formalization of a published result. Source: arXiv:2612.33204 Problem 8.1

The two-digit partizan octal game 0.45:0.23, defined by TwoDigitPartizanGame with left_d0 = 0, left_d1 = 4, left_d2 = 5, right_d0 = 0, right_d1 = 2, and right_d2 = 3.
-/

/-- The two-digit partizan octal game 0.45:0.23. -/
def game_045_023 : TwoDigitPartizanGame := ⟨0, 4, 5, 0, 2, 3⟩
