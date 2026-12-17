import AFTD.Prelude
import AFTD.Kb.Tcs.LuTernaryMultiplier

/-!
# lu_ternary_direct_obstruction

Topic: graphs   Node: bd246f2a8793

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Experiments 65166 and 65167. Obstruction to extending the direct projective construction to the remaining field.

The direct six-state construction in lu_ternary_multiplier fails over the field of order five already at two successive triplings of the singleton. In the recurrence y=(−3−tx)(t−x)^3, using the cube for the reciprocal in this field, hitting a zero denominator counts as failure. For either choice of signs at each level no starting point and final turn close the nine-step run.
-/

set_option maxHeartbeats 3200000
namespace LUTriFive

def run (x : ZMod 5) : List (ZMod 5) → Option (ZMod 5)
  | [] => some x
  | t::l => if x=t then none else run ((-3-t*x)*(t-x)^3) l

end LUTriFive

open LUTriFive in
theorem lu_ternary_direct_obstruction :
    ∀ (a b : ZMod 5), (a=3 ∨ a= -3) → (b=3 ∨ b= -3) →
      ∀ x t : ZMod 5, run x [a,-a,b,a,-a,-b,a,-a,t] ≠ some x := by
  intro a b ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide
