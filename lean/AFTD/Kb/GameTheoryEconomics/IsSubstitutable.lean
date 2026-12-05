import AFTD.Prelude

/-!
# IsSubstitutable

Topic: matching_markets   Node: 3fd3f192c03e

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

A choice function C : Finset X → Finset X on finite subsets of a type X with decidable equality is substitutable if for all finite subsets S and S' of X and every element x : X, if S' ⊆ S, x ∈ S', and x ∈ C S, then x ∈ C S'.
-/

/-- Substitutability of a choice function on finite sets. -/
def IsSubstitutable {X : Type*} [DecidableEq X] (C : Finset X → Finset X) : Prop :=
  ∀ (S S' : Finset X) (x : X), S' ⊆ S → x ∈ S' → x ∈ C S → x ∈ C S'
