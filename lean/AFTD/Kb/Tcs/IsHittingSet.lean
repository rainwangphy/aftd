import AFTD.Prelude

/-!
# isHittingSet

Topic: graphs   Node: 234d29c08e89

Provenance: formalization of a published result. Source: arXiv:2612.00371 Section 2

For a type α with decidable equality, given a finite family ℱ of finite subsets of α and a finite subset T of α, isHittingSet ℱ T asserts that T is a subset of ℱ.biUnion id and for every set L ∈ ℱ, the intersection T ∩ L is nonempty.
-/

/-- A hitting set for a family of sets ℱ is a subset of its color set meeting every member of ℱ. -/
def isHittingSet {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) (T : Finset α) : Prop :=
  T ⊆ ℱ.biUnion id ∧ ∀ L ∈ ℱ, (T ∩ L).Nonempty
