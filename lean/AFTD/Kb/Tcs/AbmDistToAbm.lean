import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanFunctionDist
import AFTD.Kb.Tcs.IsAbmFunction

/-!
# abm_dist_to_abm

Topic: combinatorics   Node: 8ae612cb90c5

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 6

The distance abm_dist_to_abm f from a Boolean function f : (Fin n → Bool) → Bool to the set of ABM functions is the infimum sInf in ℕ of boolean_function_dist f g over all g : (Fin n → Bool) → Bool such that is_abm_function g.
-/

/-- The distance from a Boolean function f to the set of ABM functions. -/
noncomputable def abm_dist_to_abm {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ := sInf {boolean_function_dist f g | (g : (Fin n → Bool) → Bool) (_ : is_abm_function g)}
