import AFTD.Prelude

/-!
# tripartite_graph_matrices

Topic: quantum_mechanics   Node: 78999bc35932

Provenance: formalization of a published result. Source: arXiv:2608.03102, §III.2, Eq. (24)

For a prime p, dimension N, and finsets A, B, C of Fin N, tripartite_graph_matrices p N A B C is the Finset of symmetric matrices Γ : Matrix (Fin N) (Fin N) (ZMod p) with zero diagonal (∀ i, Γ i i = 0) and zero intraparty entries (Γ i j = 0 whenever i, j ∈ A, or i, j ∈ B, or i, j ∈ C).
-/

/-- The set of symmetric zero-diagonal matrices with no intraparty edges. -/
noncomputable def tripartite_graph_matrices (p N : ℕ) [Fact p.Prime] (A B C : Finset (Fin N)) :
    Finset (Matrix (Fin N) (Fin N) (ZMod p)) := open scoped Classical in
  Finset.filter (fun Γ => Γ.IsSymm ∧ (∀ i, Γ i i = 0) ∧
    (∀ i j, (i ∈ A ∧ j ∈ A ∨ i ∈ B ∧ j ∈ B ∨ i ∈ C ∧ j ∈ C) → Γ i j = 0)) Finset.univ
