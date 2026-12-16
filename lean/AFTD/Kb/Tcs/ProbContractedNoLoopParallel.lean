import AFTD.Prelude
import AFTD.Kb.Tcs.PosetNonemptyOrderIsoOfCardOrderHomEqOfConnected

/-!
# probContractedNoLoopParallel

Topic: combinatorics   Node: c5db9306e03f

Provenance: formalization of a published result. Source: arXiv:2612.21051, Section 8

For a function μ : Setoid (Fin 4) → ℝ, probContractedNoLoopParallel μ is the real number given by the sum over all equivalence relations π : Setoid (Fin 4) of μ π if ¬ π.r 0 1 ∧ ¬ π.r 2 3 ∧ ¬ (π.r 0 2 ∧ π.r 1 3) ∧ ¬ (π.r 0 3 ∧ π.r 1 2) holds, and 0 otherwise.
-/

/-- Probability under μ : Setoid (Fin 4) → ℝ that edges 01 and 23 form neither loops nor parallel pairs after block contraction. -/
noncomputable def probContractedNoLoopParallel (μ : Setoid (Fin 4) → ℝ) : ℝ := open scoped Classical BigOperators in
  ∑ π : Setoid (Fin 4),
    if ¬ π.r 0 1 ∧ ¬ π.r 2 3 ∧ ¬ (π.r 0 2 ∧ π.r 1 3) ∧ ¬ (π.r 0 3 ∧ π.r 1 2)
    then μ π else 0
