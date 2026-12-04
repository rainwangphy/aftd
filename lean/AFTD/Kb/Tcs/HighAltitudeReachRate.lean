import AFTD.Prelude
import AFTD.Kb.Tcs.HighAltitudeReach

/-!
# high_altitude_reach_rate

Topic: combinatorics   Node: a6789000c007

Provenance: formalization of a published result. Source: arXiv:2612.03291 §4

The reach rate high_altitude_reach_rate is defined as the real infimum sInf in ℝ of the set of values (high_altitude_reach L : ℝ) / (L : ℝ) for all natural numbers L : ℕ satisfying 1 ≤ L.
-/

/-- The reach rate rho, the infimum over L >= 1 of R(L)/L. -/
noncomputable def high_altitude_reach_rate : ℝ :=
  sInf { (high_altitude_reach L : ℝ) / (L : ℝ) | (L : ℕ) (_ : 1 ≤ L) }
