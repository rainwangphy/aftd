import AFTD.Prelude

/-!
# matroid_is_a_covering

Topic: combinatorics   Node: 62ba65750f9f

Provenance: formalization of a published result. Source: arXiv:2612.42281

A finite family C of subsets of the ground set of a matroid M is an a-covering if every member of C is a flat of M of rank at most a, and the union of C contains the ground set E(M).
-/

/-- A family of subsets of the ground set of a matroid is an a-covering if every member is a flat of rank at most a and their union covers the ground set. -/
def matroid_is_a_covering {α : Type*} (M : Matroid α) (a : ℕ) (C : Finset (Set α)) : Prop := (∀ F ∈ C, M.IsFlat F ∧ M.eRk F ≤ a) ∧ M.E ⊆ ⋃₀ (C : Set (Set α))
