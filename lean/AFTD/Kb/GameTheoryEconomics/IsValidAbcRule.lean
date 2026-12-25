import AFTD.Prelude

/-!
# is_valid_abc_rule

Topic: social_choice   Node: c1eb700ab59d

Provenance: formalization of a published result. Source: arXiv:2612.37812 Section 2

Given types V and C with decidable equality on V and finite type C, a rule R : Finset V → ℕ → Finset (Finset C) is a valid ABC rule if for every nonempty finite subelectorate S : Finset V and every committee size k : ℕ with 0 < k and k ≤ Fintype.card C, R S k is nonempty and every committee W ∈ R S k has cardinality k.
-/

/-- A valid ABC rule outputs a non-empty set of committees of size k for each non-empty subelectorate and valid k. -/
def is_valid_abc_rule {V C : Type*} [DecidableEq V] [Fintype C]
    (R : Finset V → ℕ → Finset (Finset C)) : Prop :=
  ∀ (S : Finset V), S.Nonempty → ∀ k : ℕ, 0 < k → k ≤ Fintype.card C →
    (R S k).Nonempty ∧ ∀ W ∈ R S k, W.card = k
