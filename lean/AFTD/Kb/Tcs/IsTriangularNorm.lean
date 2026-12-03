import AFTD.Prelude

/-!
# is_triangular_norm

Topic: combinatorics   Node: 58ba108fd3ee

Provenance: formalization of a published result. Source: arXiv:2612.01228, Section 1

A binary operation T on Fin (m + 1) is a triangular norm if it satisfies commutativity T x y = T y x, associativity T (T x y) z = T x (T y z), monotonicity in its first argument (x₁ ≤ x₂ implies T x₁ y ≤ T x₂ y), and identity T x (Fin.last m) = x.
-/

/-- A discrete triangular norm on the (m+1)-element chain Fin (m + 1) with identity Fin.last m. -/
def is_triangular_norm (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) : Prop :=
  (∀ x y, T x y = T y x) ∧
  (∀ x y z, T (T x y) z = T x (T y z)) ∧
  (∀ x₁ x₂ y, x₁ ≤ x₂ → T x₁ y ≤ T x₂ y) ∧
  (∀ x, T x (Fin.last m) = x)
