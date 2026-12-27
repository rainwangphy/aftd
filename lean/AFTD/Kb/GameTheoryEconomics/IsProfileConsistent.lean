import AFTD.Prelude

/-!
# is_profile_consistent

Topic: social_choice   Node: 72a43ecdb434

Provenance: formalization of a published result. Source: arXiv:2612.37812 Definition 1

For a type C with decidable equality, a committee rule R mapping every finite nonempty type V with decidable equality, profile A : V → Finset C, and natural k to a Finset (Finset C) satisfies consistency if for all finite nonempty types V₁, V₂ with decidable equality, profiles A₁ : V₁ → Finset C, A₂ : V₂ → Finset C, and k : ℕ, whenever the intersection of Finsets R A₁ k ∩ R A₂ k is nonempty, R (Sum.elim A₁ A₂) k = R A₁ k ∩ R A₂ k.
-/

/-- An ABC rule is consistent if winning committees on profile concatenation are the intersection of winners whenever that intersection is nonempty. -/
def is_profile_consistent {C : Type*} [DecidableEq C]
    (R : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      (V → Finset C) → ℕ → Finset (Finset C)) : Prop := ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Nonempty V₁]
    [Fintype V₂] [DecidableEq V₂] [Nonempty V₂]
    (A₁ : V₁ → Finset C) (A₂ : V₂ → Finset C) (k : ℕ),
    (R A₁ k ∩ R A₂ k).Nonempty →
    R (Sum.elim A₁ A₂) k = R A₁ k ∩ R A₂ k
