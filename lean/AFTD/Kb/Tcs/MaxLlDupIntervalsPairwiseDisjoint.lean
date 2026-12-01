import AFTD.Prelude

/-!
# max_ll_dup_intervals_pairwise_disjoint

Topic: combinatorics   Node: db25432e2a8b

Provenance: formalization of a published result. Source: arXiv:2611.35916 Section 2.2

Given a type α and a finite set F : Finset (ℕ × ℕ × α) of triples, max_ll_dup_intervals_pairwise_disjoint F asserts that for all (l₁ r₁ : ℕ) (a₁ : α) and (l₂ r₂ : ℕ) (a₂ : α), if (l₁, r₁, a₁) ∈ F and (l₂, r₂, a₂) ∈ F and (l₁, r₁, a₁) ≠ (l₂, r₂, a₂), then r₁ < l₂ or r₂ < l₁.
-/

/-- Pairwise disjointness for a family of occurrence intervals. -/
def max_ll_dup_intervals_pairwise_disjoint {α : Type*} (F : Finset (ℕ × ℕ × α)) : Prop := ∀ (l₁ r₁ : ℕ) (a₁ : α) (l₂ r₂ : ℕ) (a₂ : α),
    (l₁, r₁, a₁) ∈ F → (l₂, r₂, a₂) ∈ F → (l₁, r₁, a₁) ≠ (l₂, r₂, a₂) → r₁ < l₂ ∨ r₂ < l₁
