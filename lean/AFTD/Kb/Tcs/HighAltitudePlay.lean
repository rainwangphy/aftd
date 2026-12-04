import AFTD.Prelude
import AFTD.Kb.Tcs.HighAltitudeWalk
import AFTD.Kb.Tcs.HighAltitudeWitness

/-!
# high_altitude_play

Topic: combinatorics   Node: 250703212449

Provenance: formalization of a published result. Source: arXiv:2612.03291 Definition 3.1

A play of length L : ℕ is a walk u : ℕ → ℤ with u 0 ≤ 0 such that for every step t < L from height 2 ≤ u t, u (t + 1) = u t + 1 holds if and only if there exists some s < t such that high_altitude_witness u s t.
-/

/-- A play of length L in the high-altitude game. -/
def high_altitude_play (L : ℕ) (u : ℕ → ℤ) : Prop :=
  high_altitude_walk u ∧ u 0 ≤ 0 ∧
    ∀ t < L, 2 ≤ u t → (u (t + 1) = u t + 1 ↔ ∃ s < t, high_altitude_witness u s t)
