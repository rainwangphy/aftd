import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbmFunction
import AFTD.Kb.Tcs.AbmMinTrue
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.AbmBoundary
import AFTD.Kb.Tcs.AbmIsMonotone
import AFTD.Kb.Tcs.AbmMaxFalse
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_abm_function_const_true

Topic: combinatorics   Node: 97f7f05a9b61

Provenance: helper lemma. arXiv:2612.03877 Sec. 2

For every natural number n, the constant true Boolean function (fun (_ : Fin n → Bool) => true) satisfies is_abm_function.
-/

/-- The constant true function is an ABM function. -/
theorem is_abm_function_const_true (n : ℕ) : is_abm_function (n := n) (fun _ => true) := by
  constructor
  · intro a b _; rfl
  · intro x hx y hy hxy
    simp only [abm_boundary, abm_min_true, abm_max_false, Set.mem_union, Set.mem_ofPred_eq] at hx hy
    simp at hx hy
    intro hle
    have heq : x = y := by
      by_contra hne
      exact hy x (lt_of_le_of_ne hle hne)
    exact hxy heq
