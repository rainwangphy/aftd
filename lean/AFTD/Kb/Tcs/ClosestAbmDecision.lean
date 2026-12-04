import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.BooleanFunctionDist

/-!
# closest_abm_decision

Topic: combinatorics   Node: 96343e5c3b65

Provenance: formalization of a published result. Source: arXiv:2612.03877 Sec. 7

The decision problem closest_abm_decision f k asserts that there exists an antichain boundary monotone (ABM) Boolean function g at Hamming distance at most k from f.
-/

/-- The decision problem closest_abm_decision f k asks whether there exists an ABM function g with boolean_function_dist f g ≤ k. -/
def closest_abm_decision {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) : Prop := ∃ g : (Fin n → Bool) → Bool, is_abm_function g ∧ boolean_function_dist f g ≤ k
