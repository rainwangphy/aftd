import AFTD.Prelude
import AFTD.Kb.Tcs.IsIntersectionPattern

/-!
# not_is_intersection_pattern_empty

Topic: combinatorics   Node: 80ff688b24f1

Provenance: helper lemma. arXiv:2612.40891, Section 1

For every natural number n : ℕ, the empty finset of binary vectors (∅ : Finset (Fin n → Fin 2)) is not an intersection pattern.
-/

/-- The empty set of binary vectors is not an intersection pattern. -/
theorem not_is_intersection_pattern_empty (n : ℕ) : ¬ is_intersection_pattern (∅ : Finset (Fin n → Fin 2)) := fun h => Finset.not_nonempty_empty h.1
