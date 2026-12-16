import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# StrictlyPositiveProbLaw

Topic: combinatorics   Node: e4524c588a0b

Provenance: formalization of a published result. Source: folklore

A probability distribution μ on the setoids of Fin 4 assigning strictly positive probability to every partition and summing to 1.
-/

/-- Strictly positive probability law on the partitions of a 4-element set. -/
def StrictlyPositiveProbLaw (μ : Setoid (Fin 4) → ℝ) : Prop := open scoped BigOperators in (∀ π, 0 < μ π) ∧ ∑ π, μ π = 1
