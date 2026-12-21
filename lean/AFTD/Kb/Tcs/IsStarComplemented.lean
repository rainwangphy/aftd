import AFTD.Prelude

/-!
# is_star_complemented

Topic: combinatorics   Node: 6a37a1623055

Provenance: formalization of a published result. Source: arXiv:2612.24373 Section 1, line 80

A finite family F of finite subsets of a type alpha (F : Finset (Finset alpha)) is star-complemented if for every E in F, if there exists some member F' in F disjoint from E, then there exists an element x : alpha such that for all F' in F disjoint from E, x is in F'.
-/

/-- A finite family of finsets is star-complemented if for every member, all members disjoint from it share a common point. -/
def is_star_complemented {α : Type*} (ℱ : Finset (Finset α)) : Prop := ∀ E ∈ ℱ, (∃ F ∈ ℱ, Disjoint F E) → ∃ x : α, ∀ F ∈ ℱ, Disjoint F E → x ∈ F
