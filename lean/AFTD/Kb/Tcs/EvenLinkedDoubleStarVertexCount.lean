import AFTD.Prelude
import AFTD.Kb.Tcs.EvenLinkedDoubleStar

/-!
# even_linked_double_star_vertex_count

Topic: combinatorics   Node: 3b1c3004334a

Provenance: helper lemma. arXiv:2611.19632, Section 2

The number of vertices of the even-linked double star S_{2p}(n, m) on vertex type Fin(2p) ⊕ Fin(n) ⊕ Fin(m) equals 2p + n + m.
-/

open SimpleGraph Classical

/-- The number of vertices in the even-linked double star S_{2p}(n, m) is 2p + n + m. -/
theorem even_linked_double_star_vertex_count (p n m : ℕ) :
    Fintype.card (Fin (2 * p) ⊕ Fin n ⊕ Fin m) = 2 * p + n + m := by simp <;> omega
