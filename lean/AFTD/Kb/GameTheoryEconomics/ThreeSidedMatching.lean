import AFTD.Prelude

/-!
# ThreeSidedMatching

Topic: matching_markets   Node: 31e03e0c2ee8

Provenance: formalization of a published result. Source: arXiv:2612.06382 Section 1

A matching into triples (man, woman, dog) of three sides of equal size indexed by α is given by an equivalence woman_of : α ≃ α from men to women and an equivalence dog_of : α ≃ α from women to dogs.
-/

/-- A matching of three sides indexed by α into triples (man, woman, dog). -/
structure ThreeSidedMatching (α : Type*) where
  woman_of : α ≃ α
  dog_of : α ≃ α
