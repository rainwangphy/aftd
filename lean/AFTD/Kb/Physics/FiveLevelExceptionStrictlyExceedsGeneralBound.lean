import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# five_level_exception_strictly_exceeds_general_bound

Topic: quantum_mechanics   Node: af2fef203298

Provenance: helper lemma. knowledgebase, OP-3725

The five-level exception value 1 - √3/2 is strictly greater than 2 / (3 * 5) = 2/15.
-/

/-- The five-level exception value 1 - √3/2 strictly exceeds the general bound 2/(3n) evaluated at n = 5. -/
theorem five_level_exception_strictly_exceeds_general_bound :
    2 / (3 * (5 : ℝ)) < 1 - Real.sqrt 3 / 2 := by
  num_ineq
