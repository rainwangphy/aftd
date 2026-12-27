import AFTD.Prelude

/-!
# is_canopy

Topic: combinatorics   Node: 5c427b4b7686

Provenance: formalization of a published result. Source: arXiv:2612.40891, Section 3

A set A ⊆ {0,1}^n is a canopy if every point v in A has a private coordinate p ∈ {0, ..., n-1} such that v_p = 1 and u_p = 0 for all u ∈ A \ {v}.
-/

/-- A subset of {0, 1}^n is a canopy if every vector in it has a private coordinate. -/
def is_canopy {n : ℕ} (A : Finset (Fin n → Fin 2)) : Prop := ∀ v ∈ A, ∃ p : Fin n, v p = 1 ∧ ∀ u ∈ A, u ≠ v → u p = 0
