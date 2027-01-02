import AFTD.Prelude
import AFTD.Kb.Tcs.IsColorProbabilityGraphon
import AFTD.Kb.Tcs.PathRainbowDensity

/-!
# is_path_rainbow_common

Topic: combinatorics   Node: d5b519ab4b1b

Provenance: formalization of a published result. Source: arXiv:2612.51107:277

A path with m edges is q-rainbow common if every q-colour probability graphon has rainbow copy density at most the uniform independent colouring benchmark (q)_m / q^m.
-/

/-- A path with m edges is q-rainbow common if every q-colour probability graphon has rainbow copy density at most (q)_m / q^m. -/
def is_path_rainbow_common (m q : ℕ) : Prop :=
  ∀ W : Fin q → ℝ → ℝ → ℝ, is_color_probability_graphon q W →
    path_rainbow_density m q W ≤ (Nat.descFactorial q m : ℝ) / ((q : ℝ) ^ m)
