import AFTD.Prelude

/-!
# is_product_one

Topic: combinatorics   Node: 42323b666d97

Provenance: formalization of a published result. Source: arXiv:2612.37532, Section 2

A finite multiset T over a group G is product-one if there exists a list ordering of T whose product equals the group identity 1.
-/

/-- A multiset of group elements is product-one if its elements can be ordered to have product 1. -/
def is_product_one {G : Type*} [Group G] (T : Multiset G) : Prop := ∃ l : List G, (l : Multiset G) = T ∧ l.prod = 1
