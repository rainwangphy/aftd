import AFTD.Prelude

/-!
# has_bipartite_pc_cycle_factor

Topic: graphs   Node: 014ef79e5495

Provenance: formalization of a published result. Source: arXiv:2611.38955

An edge-colored complete balanced bipartite graph K_{n,n} with coloring c has a properly colored cycle factor if there exist two disjoint perfect matchings π₁, π₂ such that incident edges at each vertex have distinct colors.
-/

/-- Predicate for an edge-colored complete balanced bipartite graph to admit a properly colored cycle factor. -/
def has_bipartite_pc_cycle_factor {n : ℕ} {Color : Type*} (c : Fin n → Fin n → Color) : Prop := ∃ (π₁ π₂ : Equiv.Perm (Fin n)),
  (∀ a : Fin n, π₁ a ≠ π₂ a) ∧
  (∀ a : Fin n, c a (π₁ a) ≠ c a (π₂ a)) ∧
  (∀ a₁ a₂ : Fin n, π₁ a₁ = π₂ a₂ → c a₁ (π₁ a₁) ≠ c a₂ (π₂ a₂))
