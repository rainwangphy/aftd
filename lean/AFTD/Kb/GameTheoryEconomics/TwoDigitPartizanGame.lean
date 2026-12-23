import AFTD.Prelude

/-!
# TwoDigitPartizanGame

Topic: combinatorial_games   Node: c72afe06f904

Provenance: formalization of a published result. Source: arXiv:2612.33204 Section 2.1

A structure TwoDigitPartizanGame storing six natural numbers: left_d0, left_d1, and left_d2 representing Left's octal digits d0, d1, d2, and right_d0, right_d1, and right_d2 representing Right's octal digits d0, d1, d2.
-/

/-- Rules of a two-digit partizan octal game specified by the digits (d0, d1, d2) for Left and Right. -/
structure TwoDigitPartizanGame where
  left_d0 : ℕ
  left_d1 : ℕ
  left_d2 : ℕ
  right_d0 : ℕ
  right_d1 : ℕ
  right_d2 : ℕ
  deriving DecidableEq, Repr
