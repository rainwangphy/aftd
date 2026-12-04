import AFTD.Prelude
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.AbmBoundary

/-!
# is_abm_function

Topic: combinatorics   Node: cf69b1ac11ae

Provenance: formalization of a published result. Source: arXiv:2612.03877 Definition 2.2

A Boolean function f : (Fin n → Bool) → Bool is an antichain boundary monotone (ABM) function (is_abm_function f) if abm_is_monotone f and its boundary abm_boundary f is an antichain under the pointwise partial order (· ≤ ·).
-/

/-- A Boolean function f : (Fin n → Bool) → Bool is an ABM function if it is monotone and its boundary is an antichain. -/
def is_abm_function {n : ℕ} (f : (Fin n → Bool) → Bool) : Prop := abm_is_monotone f ∧ IsAntichain (· ≤ ·) (abm_boundary f)
