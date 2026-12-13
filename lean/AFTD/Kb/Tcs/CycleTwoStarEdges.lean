import AFTD.Prelude

/-!
# cycle_two_star_edges

Topic: graphs   Node: d3840c60432c

Provenance: formalization of a published result. Source: arXiv:2612.13631, OP-3534

Given natural numbers n and k, a function v : Fin (2 * k) → Fin n, and an index g : Fin (2 * k), cycle_two_star_edges n k v g is the finset of unordered pairs in Sym2 (Fin n) formed by the union of edges s(v 0, v i) for all even i : Fin (2 * k) with i ≠ 0 and edges s(v g, v j) for all odd j : Fin (2 * k) with j ≠ g.
-/

/-- The 2k-2 shortcut edges forming two stars centered at v_0 and v_g. -/
def cycle_two_star_edges (n k : ℕ) (v : Fin (2 * k) → Fin n) (g : Fin (2 * k)) :
    Finset (Sym2 (Fin n)) := ((Finset.univ : Finset (Fin (2 * k))).filter (fun i => Even i.val ∧ i.val ≠ 0)).image
    (fun i => s(v ⟨0, by have := i.isLt; omega⟩, v i)) ∪
  ((Finset.univ : Finset (Fin (2 * k))).filter (fun j => Odd j.val ∧ j ≠ g)).image
    (fun j => s(v g, v j))
