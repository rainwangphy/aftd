import AFTD.Prelude

/-!
# increasing_family_comp

Topic: combinatorics   Node: c3d3e75db5b5

Provenance: formalization of a published result. Source: arXiv:2612.46904 Section 2

Given a finite type U with decidable equality and two families of finite subsets A, B : Finset (Finset U), increasing_family_comp A B is defined as the finset of all subsets S : Finset U such that there exist a ∈ A and b ∈ B satisfying Disjoint a b and a ∪ b ⊆ S.
-/

/-- Composition of two set families: sets containing the union of disjoint members. -/
def increasing_family_comp {U : Type*} [Fintype U] [DecidableEq U]
    (A B : Finset (Finset U)) : Finset (Finset U) := Finset.univ.filter (fun S => ∃ a ∈ A, ∃ b ∈ B, Disjoint a b ∧ a ∪ b ⊆ S)
