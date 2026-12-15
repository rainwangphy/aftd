import AFTD.Prelude
import AFTD.Kb.Tcs.GhostBound
import AFTD.Kb.Tcs.GhostBoundOne

/-!
# ghost_bound_even

Topic: combinatorics   Node: c5c1e8552890

Provenance: helper lemma. step towards zero_sum_support_perfect_matching_attaining

For any natural number h, ghost_bound (2 * h) = 3 * h ^ 2 - h.
-/

/-- Evaluating ghost_bound at an even integer 2 * h yields 3 * h ^ 2 - h. -/
theorem ghost_bound_even (h : ℕ) : ghost_bound (2 * h) = 3 * h ^ 2 - h := by first | exact ghost_bound_one | (apply ghost_bound_one <;> assumption) | (apply ghost_bound_one <;> simp_all) | simpa using ghost_bound_one | (simp only [ghost_bound] at *; first | exact ghost_bound_one | (apply ghost_bound_one <;> assumption) | (apply ghost_bound_one <;> simp_all) | simpa using ghost_bound_one)
