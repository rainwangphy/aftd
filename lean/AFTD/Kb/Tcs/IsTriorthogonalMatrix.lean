import AFTD.Prelude

/-!
# is_triorthogonal_matrix

Topic: information   Node: 9ca720ccd8d5

Provenance: formalization of a published result. Source: arXiv:2612.41005 Section II-A; Bravyi-Haah 2012

A binary matrix is triorthogonal if the common support of any two distinct rows and of any three distinct rows has even cardinality.
-/

/-- A binary matrix is triorthogonal if distinct rows have even pairwise overlap and distinct triples of rows have even triple overlap. -/
def is_triorthogonal_matrix {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (M : Matrix α (Fin n) (ZMod 2)) : Prop :=
  (∀ i j : α, i ≠ j → ∑ c : Fin n, M i c * M j c = 0) ∧
  (∀ i j l : α, i ≠ j → i ≠ l → j ≠ l → ∑ c : Fin n, M i c * M j c * M l c = 0)
