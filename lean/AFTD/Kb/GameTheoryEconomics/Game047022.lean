import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoDigitPartizanGame

/-!
# game_047_022

Topic: combinatorial_games   Node: 6cdeda8e16ad

Provenance: formalization of a published result. Source: arXiv:2612.33204 Problem 8.1

The two-digit partizan octal game 0.47:0.22, defined by TwoDigitPartizanGame with left_d0 = 0, left_d1 = 4, left_d2 = 7, right_d0 = 0, right_d1 = 2, and right_d2 = 2.
-/

/-- The two-digit partizan octal game 0.47:0.22. -/
def game_047_022 : TwoDigitPartizanGame := ⟨0, 4, 7, 0, 2, 2⟩
