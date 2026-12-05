import AFTD.Prelude

/-!
# matrix_two_total_graph

Topic: graphs   Node: bb47fc3cf799

Provenance: formalization of a published result. Source: arXiv:2611.41469 Section 1

The total graph tau(M_2(R)) is the simple graph with vertex set M_2(R) where distinct matrices A, B are adjacent if and only if det(A + B) = 0.
-/

/-- The total graph of M₂(Fq), where distinct matrices are adjacent if their sum has determinant zero. -/
def matrix_two_total_graph (Fq : Type*) [CommRing Fq] : SimpleGraph (Matrix (Fin 2) (Fin 2) Fq) := {
  Adj := fun A B => A ≠ B ∧ (A + B).det = 0
  symm := ⟨fun A B h => ⟨h.1.symm, by rw [add_comm, h.2]⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩
}
