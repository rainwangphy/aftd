import AFTD.Prelude

/-!
# are_equivalent_multidim_matrices

Topic: combinatorics   Node: ea414af48615

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1 line 94

Two real d-dimensional matrices A, B : (Fin d → Fin n) → ℝ of order n are equivalent if there exist a permutation σ of Fin d and a family of permutations τ : Fin d → Equiv.Perm (Fin n) such that for every index α : Fin d → Fin n, B α = A (fun i => τ i (α (σ i))).
-/

/-- Two real multidimensional matrices are equivalent if one is obtained by permuting coordinate directions and layer values. -/
def are_equivalent_multidim_matrices {d n : ℕ} (A B : (Fin d → Fin n) → ℝ) : Prop := ∃ (σ : Equiv.Perm (Fin d)) (τ : Fin d → Equiv.Perm (Fin n)), ∀ α : Fin d → Fin n, B α = A (fun i => τ i (α (σ i)))
