import AFTD.Prelude

/-!
# even_cycle_arc_vertices

Topic: graphs   Node: 1d8b21530335

Provenance: formalization of a published result. Source: scout/2612-13631-asymptotically-optimal-edge-placement-for-algebraic-connect.md

For natural numbers n, k, m with 0 < n, an integer offset function h : Fin (2 * k) → ℤ, integers s and dir, and an index j : Fin (2 * k), this is the vertex in Fin n obtained by starting at s and advancing by dir * ∑_{i < j} (m + h i) modulo n.
-/

/-- Endpoint positions on C_n with gap spacing m + h_j from a start s in direction dir. -/
def even_cycle_arc_vertices (n k m : ℕ) (h : Fin (2 * k) → ℤ) (s : ℤ) (dir : ℤ) (hn : 0 < n) (j : Fin (2 * k)) : Fin n := ⟨(s + dir * (∑ i : Fin (2 * k), if i.val < j.val then ((m : ℤ) + h i) else 0)).natMod n, Int.natMod_lt (by omega)⟩
