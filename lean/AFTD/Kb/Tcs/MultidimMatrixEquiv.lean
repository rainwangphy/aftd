import AFTD.Prelude

/-!
# multidim_matrix_equiv

Topic: combinatorics   Node: c471e69fb02e

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1

Two d-dimensional matrices A and B of order n with entries in a type α are equivalent if there exist a permutation τ of coordinate directions and coordinate-wise permutations σ of values such that B x = A (fun i => σ i (x (τ i))) for all x.
-/

/-- Equivalence of d-dimensional matrices under coordinate permutations and layer permutations. -/
def multidim_matrix_equiv {α : Type*} {d n : ℕ} (A B : (Fin d → Fin n) → α) : Prop := ∃ (τ : Equiv.Perm (Fin d)) (σ : Fin d → Equiv.Perm (Fin n)), ∀ x : Fin d → Fin n, B x = A (fun i => σ i (x (τ i)))
