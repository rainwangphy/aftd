import AFTD.Prelude

/-!
# is_tripartite_perfect_matching

Topic: combinatorics   Node: 24c542fdc5b2

Provenance: formalization of a published result. Source: arXiv:2612.18349, Section II

Given a type α, a finite set of triples M : Finset (α × α × α), and three finite subsets U, V, W : Finset α of the same universe α, is_tripartite_perfect_matching M U V W asserts that M ⊆ U ×ˢ (V ×ˢ W), M has the same cardinality as U, V, and W, and the coordinate projections from M to the first, second, and third coordinates are all injective on M.
-/

/-- Predicate that a subset M of U × V × W is a 3-dimensional perfect matching covering each element of U, V, W exactly once. -/
def is_tripartite_perfect_matching {α : Type*} (M : Finset (α × α × α)) (U V W : Finset α) : Prop :=
  M ⊆ U ×ˢ (V ×ˢ W) ∧
  M.card = U.card ∧
  M.card = V.card ∧
  M.card = W.card ∧
  (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.1 = t₂.1 → t₁ = t₂) ∧
  (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.2.1 = t₂.2.1 → t₁ = t₂) ∧
  (∀ t₁ ∈ M, ∀ t₂ ∈ M, t₁.2.2 = t₂.2.2 → t₁ = t₂)
