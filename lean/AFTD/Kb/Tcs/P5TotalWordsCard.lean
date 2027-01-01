import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStarVertexCount

/-!
# p5_total_words_card

Topic: combinatorics   Node: 9d9b31d33cef

Provenance: helper lemma. arXiv:2612.51107 Section 2.3

The total number of block assignments from Fin 5 to Fin 3 is 3^5 = 243.
-/

/-- Total number of block assignments from Fin 5 to Fin 3 is 243. -/
theorem p5_total_words_card : Fintype.card (Fin 5 → Fin 3) = 243 := by first | exact even_linked_double_star_vertex_count | (apply even_linked_double_star_vertex_count <;> assumption) | (apply even_linked_double_star_vertex_count <;> simp_all) | simpa using even_linked_double_star_vertex_count
