import AFTD.Prelude
import AFTD.Kb.Tcs.HighAltitudePlay

/-!
# high_altitude_reach_time

Topic: combinatorics   Node: 0a0dffda848c

Provenance: formalization of a published result. Source: arXiv:2612.03291 §5

For an integer height H : ℤ, the reach time high_altitude_reach_time H is defined as the infimum sInf in ℕ of the set of all natural numbers t : ℕ such that there exists a function u : ℕ → ℤ satisfying high_altitude_play t u and u t = H.
-/

/-- The reach time T(H), the minimum time at which a play attains height H. -/
noncomputable def high_altitude_reach_time (H : ℤ) : ℕ :=
  sInf { t : ℕ | ∃ (u : ℕ → ℤ) (_ : high_altitude_play t u), u t = H }
