import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# probSeparated12

Topic: combinatorics   Node: 6faf4669237f

Provenance: formalization of a published result. Source: arXiv:2612.21051, Section 8

For a function μ : Setoid (Fin 4) → ℝ, probSeparated12 μ is the real number defined by the sum over all π : Setoid (Fin 4) such that ¬ π.r 0 1 of μ π.
-/

/-- Probability that elements 0 and 1 are separated under μ : Setoid (Fin 4) → ℝ. -/
noncomputable def probSeparated12 (μ : Setoid (Fin 4) → ℝ) : ℝ := open scoped Classical BigOperators in ∑ π : Setoid (Fin 4), if ¬ π.r 0 1 then μ π else 0
