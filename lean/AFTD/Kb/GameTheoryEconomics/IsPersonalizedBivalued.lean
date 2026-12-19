import AFTD.Prelude

/-!
# is_personalized_bivalued

Topic: fair_division   Node: 0a956849d31b

Provenance: formalization of a published result. Source: scout/2612-28336-epistemic-pairwise-maximin-share-four-agents-and-beyond.md:620

An item value profile u : Agent → Item → ℝ is personalized bivalued if for each agent i, there exist real numbers a and b with 0 <= b <= a such that for every item g, u i g = a or u i g = b.
-/

/-- Predicate for personalized bivalued item valuations where each agent has two nonnegative values. -/
def is_personalized_bivalued {Agent Item : Type*} (u : Agent → Item → ℝ) : Prop :=
  ∀ i : Agent, ∃ a b : ℝ, 0 ≤ b ∧ b ≤ a ∧ ∀ g : Item, u i g = a ∨ u i g = b
