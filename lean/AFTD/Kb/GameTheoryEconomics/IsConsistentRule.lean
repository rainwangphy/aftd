import AFTD.Prelude

/-!
# is_consistent_rule

Topic: social_choice   Node: dd0d030d1e15

Provenance: formalization of a published result. Source: arXiv:2612.37812 Def. 1

Given types V and C with decidable equality on V and C, a multiwinner voting rule R : Finset V → ℕ → Finset (Finset C) is consistent if for all disjoint nonempty finite subelectorates S₁, S₂ : Finset V and every natural number k : ℕ, if the intersection R S₁ k ∩ R S₂ k is nonempty, then R (S₁ ∪ S₂) k = R S₁ k ∩ R S₂ k.
-/

/-- An ABC rule on subelectorates is consistent if winning committees on disjoint subelectorates with nonempty intersection agree on their union. -/
def is_consistent_rule {V C : Type*} [DecidableEq V] [DecidableEq C]
    (R : Finset V → ℕ → Finset (Finset C)) : Prop :=
  ∀ (S₁ S₂ : Finset V), Disjoint S₁ S₂ → S₁.Nonempty → S₂.Nonempty → ∀ k : ℕ,
    (R S₁ k ∩ R S₂ k).Nonempty → R (S₁ ∪ S₂) k = R S₁ k ∩ R S₂ k
