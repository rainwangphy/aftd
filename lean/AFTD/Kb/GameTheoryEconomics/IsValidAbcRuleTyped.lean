import AFTD.Prelude

/-!
# is_valid_abc_rule_typed

Topic: social_choice   Node: d4b990c9ef92

Provenance: formalization of a published result. Source: arXiv:2612.37812 Section 2

For a finite type C with decidable equality, a committee rule R mapping every finite nonempty type V with decidable equality, profile A : V → Finset C, and natural k to a Finset (Finset C) is valid if for all finite nonempty types V with decidable equality, profiles A, and 1 ≤ k ≤ Fintype.card C, R A k is nonempty and every committee W ∈ R A k satisfies W.card = k.
-/

/-- A typed approval-based committee (ABC) rule outputs a nonempty set of size-k committees for every nonempty electorate and valid committee size. -/
def is_valid_abc_rule_typed {C : Type*} [Fintype C] [DecidableEq C]
    (R : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V],
      (V → Finset C) → ℕ → Finset (Finset C)) : Prop := ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → Finset C) (k : ℕ),
    1 ≤ k → k ≤ Fintype.card C → (R A k).Nonempty ∧ ∀ W ∈ R A k, W.card = k
