import AFTD.Prelude
import AFTD.Kb.Tcs.P4RainbowDensity
import AFTD.Kb.Tcs.IsProbGraphon

/-!
# is_p4_rainbow_common

Topic: combinatorics   Node: 95b416e2421f

Provenance: formalization of a published result. Source: arXiv:2612.51107, Section Graph limits and rainbow commonness

A palette of size q is rainbow common for the path P_4 if for every q-colour probability graphon W satisfying is_prob_graphon q W, the rainbow density p4_rainbow_density W is at most ((q : ℝ) * (q - 1) * (q - 2)) / (q : ℝ) ^ 3.
-/

/-- The path P_4 is q-rainbow common if every q-colour probability graphon has rainbow density at most (q * (q - 1) * (q - 2)) / q^3. -/
def is_p4_rainbow_common (q : ℕ) : Prop := ∀ (W : ℝ → ℝ → Fin q → ℝ), is_prob_graphon q W →
    p4_rainbow_density W ≤ ((q : ℝ) * (q - 1) * (q - 2)) / (q : ℝ) ^ 3
