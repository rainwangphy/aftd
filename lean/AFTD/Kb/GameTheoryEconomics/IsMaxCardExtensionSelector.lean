import AFTD.Prelude

/-!
# is_max_card_extension_selector

Topic: mechanism_design   Node: 61739f15c191

Provenance: formalization of a published result. Source: arXiv:2612.01278, Algorithm 2 (the step S_a ← argmax{|T| : T ⊆ E_a, S* ∪ T ∈ F}) with the paper's consistent tie-breaking rule (footnote 1): the choice is a fixed function of the current set S* and the candidate set E_a.

Definition. With U : Type* implicit and [DecidableEq U], is_max_card_extension_selector takes, in this order, Indep : Finset U → Prop and pick : Finset U → Finset U → Finset U, and returns the Prop: for all S X : Finset U, if Indep S then pick S X ⊆ X ∧ Indep (S ∪ pick S X) ∧ ∀ T : Finset U, T ⊆ X → Indep (S ∪ T) → T.card ≤ (pick S X).card. That is, whenever S is independent, pick S X is a maximum-cardinality subset T of X such that S ∪ T is independent.
-/

def is_max_card_extension_selector {U : Type*} [DecidableEq U] (Indep : Finset U → Prop)
    (pick : Finset U → Finset U → Finset U) : Prop := ∀ S X : Finset U, Indep S → pick S X ⊆ X ∧ Indep (S ∪ pick S X) ∧ ∀ T : Finset U, T ⊆ X → Indep (S ∪ T) → T.card ≤ (pick S X).card
