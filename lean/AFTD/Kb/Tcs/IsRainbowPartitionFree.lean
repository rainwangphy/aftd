import AFTD.Prelude

/-!
# is_rainbow_partition_free

Topic: combinatorics   Node: 88b84bae8c14

Provenance: formalization of a published result. Source: arXiv:2612.30376 Section 1

A colouring of the non-empty proper subsets of a finite set is rainbow-partition-free if no partition of the ground set into at least two parts has all its parts receiving pairwise distinct colours.
-/

/-- A colouring of the non-empty proper subsets is rainbow-partition-free if no partition has all distinct colours. -/
def is_rainbow_partition_free {α X : Type*} [DecidableEq α] [Fintype α]
    (f : {S : Finset α // S.Nonempty ∧ S ≠ Finset.univ} → X) : Prop := ∀ (P : Finpartition (⊤ : Finset α)), 2 ≤ P.parts.card →
    ¬ ∀ ⦃s₁ : Finset α⦄, s₁ ∈ P.parts → ∀ ⦃s₂ : Finset α⦄, s₂ ∈ P.parts →
      ∀ (hp₁ : s₁.Nonempty ∧ s₁ ≠ Finset.univ) (hp₂ : s₂.Nonempty ∧ s₂ ≠ Finset.univ),
        f ⟨s₁, hp₁⟩ = f ⟨s₂, hp₂⟩ → s₁ = s₂
