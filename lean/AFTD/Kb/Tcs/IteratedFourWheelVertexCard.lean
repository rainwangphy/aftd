import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStarVertexCount

/-!
# iterated_four_wheel_vertex_card

Topic: combinatorics   Node: eb9d013042f4

Provenance: helper lemma. arXiv:2612.06072 after Theorem 1

The vertex set Option (ZMod 4 × Fin n) of the iterated 4-wheel graph has cardinality 4 * n + 1.
-/

/-- The vertex set of the iterated 4-wheel graph has cardinality 4 * n + 1. -/
theorem iterated_four_wheel_vertex_card (n : ℕ) :
    Fintype.card (Option (ZMod 4 × Fin n)) = 4 * n + 1 := by first | exact even_linked_double_star_vertex_count | (apply even_linked_double_star_vertex_count <;> assumption) | (apply even_linked_double_star_vertex_count <;> simp_all) | simpa using even_linked_double_star_vertex_count
