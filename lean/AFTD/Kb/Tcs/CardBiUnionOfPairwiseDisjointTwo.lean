import AFTD.Prelude

/-!
# card_biUnion_of_pairwise_disjoint_two

Topic: combinatorics   Node: 9c0588613f6c

Provenance: helper lemma. arXiv:2612.16887 Section 1, paragraph 1

For any pairwise disjoint family of 2-element sets P indexed by ι, and any finite index subset I, the cardinality of ⋃_{i ∈ I} P i is 2 * |I|.
-/

/-- The union of a subfamily of pairwise disjoint two-element sets has cardinality twice the index set cardinality. -/
theorem card_biUnion_of_pairwise_disjoint_two {α ι : Type*} [DecidableEq α]
    (P : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hcard : ∀ i, (P i).card = 2) (I : Finset ι) :
    (I.biUnion P).card = 2 * I.card := by
  have hp : (I : Set ι).PairwiseDisjoint P := by
    intro i _ j _ hij
    exact hdisj i j hij
  rw [Finset.card_biUnion hp]
  simp [hcard, mul_comm]
