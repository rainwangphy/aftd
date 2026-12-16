import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# probSeparated34

Topic: combinatorics   Node: b9f3fd80046a

Provenance: formalization of a published result. Source: arXiv:2612.21051, Section 8

For a function μ : Setoid (Fin 4) → ℝ, probSeparated34 μ is the real number defined by the sum over all π : Setoid (Fin 4) such that ¬ π.r 2 3 of μ π.
-/

/-- Probability that elements 2 and 3 are separated under μ : Setoid (Fin 4) → ℝ. -/
noncomputable def probSeparated34 (μ : Setoid (Fin 4) → ℝ) : ℝ := open scoped Classical BigOperators in ∑ π : Setoid (Fin 4), if ¬ π.r 2 3 then μ π else 0
