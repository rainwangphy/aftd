import AFTD.Prelude

/-!
# is_wicket

Topic: combinatorics   Node: e1bb3b48b591

Provenance: formalization of a published result. Source: arXiv:2612.50041 Definition 1.3

Given two column edges C : Fin 2 -> Finset V and three row edges R : Fin 3 -> Finset V in a type V with decidable equality, is_wicket C R holds if C 0 and C 1 are disjoint, R is pairwise disjoint, and each row intersects each column in exactly one element.
-/

/-- A wicket consists of two disjoint columns and three pairwise disjoint rows each meeting each column in one vertex. -/
def is_wicket {V : Type*} [DecidableEq V] (C : Fin 2 → Finset V) (R : Fin 3 → Finset V) : Prop := Disjoint (C 0) (C 1) ∧
  (∀ i i', i ≠ i' → Disjoint (R i) (R i')) ∧
  (∀ i j, (R i ∩ C j).card = 1)
