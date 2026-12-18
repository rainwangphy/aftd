import AFTD.Prelude

/-!
# complete_graph_minus_edge

Topic: combinatorics   Node: 044f468c56b3

Provenance: formalization of a published result. Source: arXiv:2612.26438, Theorem 1.1

The graph K_p - e on the vertex set Fin p (for p ≥ 2) obtained by deleting the single edge connecting vertices 0 and 1 from the complete graph K_p.
-/

/-- The complete graph on Fin p minus the edge between 0 and 1, for p ≥ 2. -/
def complete_graph_minus_edge (p : ℕ) (hp : 2 ≤ p) : SimpleGraph (Fin p) := {
  Adj := fun u v => u ≠ v ∧ ¬ ((u = ⟨0, by omega⟩ ∧ v = ⟨1, by omega⟩) ∨
                              (u = ⟨1, by omega⟩ ∧ v = ⟨0, by omega⟩))
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    intro h2
    apply h.2
    tauto⟩
  loopless := ⟨by
    intro u h
    exact h.1 rfl⟩
}
