import AFTD.Prelude

/-!
# transversal_hall_deficiency_leaf_partition

Topic: combinatorics   Node: 260f10ff8ff4

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

For any finite family of neighborhoods there is a subfamily S with at most |S| neighbors such that every remaining set of rows has at least its own number of neighbors outside N(S).
-/

open Finset in
open scoped Classical in
theorem transversal_hall_deficiency_leaf_partition {I J : Type*} [DecidableEq I] [DecidableEq J]
    (C : Finset I) (N : I → Finset J) :
    ∃ S ⊆ C, (S.biUnion N).card ≤ S.card ∧
      ∀ T ⊆ C \ S, T.card ≤ (T.biUnion N \ S.biUnion N).card := by
  classical
  let score (S : Finset I) : ℤ := (S.card : ℤ) - (S.biUnion N).card
  obtain ⟨S,hS,hmax⟩ := C.powerset.exists_max_image score ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hSC := mem_powerset.mp hS
  refine ⟨S,hSC,?_,?_⟩
  · have h := hmax ∅ (mem_powerset.mpr (empty_subset _))
    simp [score] at h
    omega
  · intro T hT
    have tc : T ⊆ C := fun i hi => (mem_sdiff.mp (hT hi)).1
    have dj : Disjoint T S := disjoint_left.mpr (fun i hi hs => (mem_sdiff.mp (hT hi)).2 hs)
    have h := hmax (T ∪ S) (mem_powerset.mpr (union_subset tc hSC))
    have jump : ((T.biUnion N) \ (S.biUnion N)).card + (S.biUnion N).card =
        (T.biUnion N ∪ S.biUnion N).card := by
      rw [← card_union_of_disjoint disjoint_sdiff_self_left, sdiff_union_self_eq_union]
    simp only [score,card_union_of_disjoint dj,Finset.union_biUnion] at h
    omega
