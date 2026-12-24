import AFTD.Prelude

/-!
# has_star

Topic: learning   Node: f37a0f5350e6

Provenance: formalization of a published result. Source: arXiv:2612.37345 Shattering, Stars, and Thresholds, Section 1.1

A concept class H ⊆ {0,1}^X contains a star of order q if there exist a center h₀ ∈ H, distinct points x₀, …, x_{q-1} ∈ X, and rays h₀, …, h_{q-1} ∈ H such that for all i, j < q, h_i(x_j) ≠ h₀(x_j) if and only if i = j.
-/

/-- A concept class H has a star of order q if there exist a center and q rays and points differing only on the diagonal. -/
def has_star {X : Type*} (H : Set (X → Bool)) (q : ℕ) : Prop := ∃ (h0 : X → Bool) (_ : h0 ∈ H) (x : Fin q → X) (h : Fin q → (X → Bool)),
    (∀ i, h i ∈ H) ∧ Function.Injective x ∧ ∀ i j : Fin q, (h i (x j) ≠ h0 (x j)) ↔ i = j
