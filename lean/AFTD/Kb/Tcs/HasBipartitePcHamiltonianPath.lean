import AFTD.Prelude

/-!
# has_bipartite_pc_hamiltonian_path

Topic: graphs   Node: 111c6c21ad53

Provenance: formalization of a published result. Source: arXiv:2611.38955

An edge-colored complete balanced bipartite graph K_{n,n} with coloring c contains a properly colored Hamiltonian path if there exist orderings of both partite sets along which consecutive edges have distinct colors.
-/

/-- Predicate for an edge-colored complete balanced bipartite graph to contain a properly colored Hamiltonian path. -/
def has_bipartite_pc_hamiltonian_path {n : ℕ} {Color : Type*} (c : Fin n → Fin n → Color) : Prop := ∃ (σ τ : Equiv.Perm (Fin n)),
  (∀ i : Fin (n - 1),
    c (σ ⟨i.val, by omega⟩) (τ ⟨i.val, by omega⟩) ≠ c (σ ⟨i.val + 1, by omega⟩) (τ ⟨i.val, by omega⟩)) ∧
  (∀ i : Fin (n - 1),
    c (σ ⟨i.val + 1, by omega⟩) (τ ⟨i.val, by omega⟩) ≠ c (σ ⟨i.val + 1, by omega⟩) (τ ⟨i.val + 1, by omega⟩))
