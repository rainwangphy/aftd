import AFTD.Prelude
import AFTD.Kb.Tcs.HighAltitudePlay

/-!
# high_altitude_reach

Topic: combinatorics   Node: 5d22db9d8960

Provenance: formalization of a published result. Source: arXiv:2612.03291 Definition 3.1

For a natural number L : ℕ, the reach high_altitude_reach L is defined as the supremum sSup in ℤ of the set of all integers y : ℤ such that there exists a function u : ℕ → ℤ satisfying high_altitude_play L u and a natural number t ≤ L such that u t = y.
-/

/-- The reach R(L), the greatest height attained by a play of length L at or before time L. -/
noncomputable def high_altitude_reach (L : ℕ) : ℤ :=
  sSup { y : ℤ | ∃ (u : ℕ → ℤ) (_ : high_altitude_play L u) (t : ℕ) (_ : t ≤ L), u t = y }
