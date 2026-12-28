import AFTD.Prelude

/-!
# hammingCubeGraph

Topic: graphs   Node: 2b6fb5989723

Provenance: formalization of a published result. Source: arXiv:2612.38329 Section 1

Given a dimension d : ℕ and a type α, hammingCubeGraph d α is the SimpleGraph on vertices Fin d → α where two vertices x and y are adjacent if and only if there exists an index i : Fin d such that x i ≠ y i and for all j ≠ i, x j = y j.
-/

/-- The Hamming graph H_d(α) on vertices Fin d → α with adjacency between vectors differing in exactly one coordinate. -/
def hammingCubeGraph (d : ℕ) (α : Type*) : SimpleGraph (Fin d → α) := {
  Adj := fun x y => ∃ i : Fin d, x i ≠ y i ∧ ∀ j ≠ i, x j = y j
  symm := ⟨by
    rintro x y ⟨i, hne, heq⟩
    exact ⟨i, hne.symm, fun j hj => (heq j hj).symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hne, -⟩
    exact hne rfl⟩
}
