import AFTD.Prelude

/-!
# is_party_list_profile

Topic: social_choice   Node: 041725a2f9a6

Provenance: formalization of a published result. Source: arXiv:2612.37812 Section 2.2, Definition 4

An approval profile A represented as a multiset of ballots is a party-list profile if any two ballots in A are either identical or disjoint.
-/

/-- Predicate stating that an approval profile is a party-list profile. -/
def is_party_list_profile {C : Type*} [DecidableEq C] (A : Multiset (Finset C)) : Prop := ∀ B₁ ∈ A, ∀ B₂ ∈ A, B₁ = B₂ ∨ Disjoint B₁ B₂
