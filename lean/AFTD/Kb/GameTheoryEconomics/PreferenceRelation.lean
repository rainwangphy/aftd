import AFTD.Prelude

/-!
# PreferenceRelation

Topic: social_choice   Node: 3d0560e2eb5f

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2

A preference relation on a set of alternatives A is a complete and transitive binary relation on A.
-/

/-- A preference relation on alternatives A: a complete and transitive binary relation. -/
structure PreferenceRelation (A : Type*) where
  rel : A → A → Prop
  total : ∀ x y, rel x y ∨ rel y x
  trans : ∀ x y z, rel x y → rel y z → rel x z
