import AFTD.Prelude

/-!
# biUnion_injective_of_pairwise_disjoint_nonempty

Topic: combinatorics   Node: d927ac87475a

Provenance: helper lemma. arXiv:2612.16887 Section 1, paragraph 1

Let α and ι be types with decidable equality. For any family P : ι → Finset α of nonempty finite subsets of α that is pairwise disjoint (for all i, j : ι with i ≠ j, P i and P j are disjoint), the mapping from Finset ι to Finset α sending each I to I.biUnion P is injective.
-/

/-- The map taking an index set to the union of a pairwise disjoint family of nonempty finite sets is injective. -/
theorem biUnion_injective_of_pairwise_disjoint_nonempty {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : ι → Finset α) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty) :
    Function.Injective (fun I : Finset ι => I.biUnion P) := by
  intro I J h
  dsimp at h
  ext i
  have sub : ∀ {A B : Finset ι}, A.biUnion P = B.biUnion P → ∀ {i : ι}, i ∈ A → i ∈ B := by
    intro A B hAB j hj
    obtain ⟨x, hx⟩ := hne j
    have hxAB : x ∈ B.biUnion P := by
      rw [← hAB]
      exact Finset.mem_biUnion.mpr ⟨j, hj, hx⟩
    obtain ⟨k, hk, hkx⟩ := Finset.mem_biUnion.mp hxAB
    by_cases hjk : j = k
    · rwa [hjk]
    · exfalso
      exact Finset.disjoint_iff_ne.mp (hdisj j k hjk) x hx x hkx rfl
  exact ⟨sub h, sub h.symm⟩
