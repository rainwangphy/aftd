import AFTD.Prelude
import AFTD.Kb.Tcs.FK3Vertex
import AFTD.Kb.Tcs.FK3

/-!
# f_k_3_card

Topic: graphs   Node: 891a79bb52de

Provenance: formalization of a published result. Source: arXiv:2612.38727 Section 2

For every integer k ≥ 4, the hypergraph f_k_3 k hk has exactly 20 edges.
-/

private lemma f_k_3_card_card_four {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  simp [hab, hac, had, hbc, hbd, hcd]

/-- The hypergraph F_{k,3} has exactly 20 edges. -/
theorem f_k_3_card (k : ℕ) (hk : 4 ≤ k) : (f_k_3 k hk).card = 20 := by
  unfold f_k_3
  let A : Finset (Finset (FK3Vertex k)) :=
    ({ {FK3Vertex.core 0, FK3Vertex.core 1, FK3Vertex.core 2, FK3Vertex.x} ∪
          Finset.image (FK3Vertex.t 0) Finset.univ,
        {FK3Vertex.core 0, FK3Vertex.core 2, FK3Vertex.x} ∪
          Finset.image FK3Vertex.z Finset.univ,
        {FK3Vertex.core 3, FK3Vertex.core 4, FK3Vertex.core 5, FK3Vertex.x} ∪
          Finset.image (FK3Vertex.t 1) Finset.univ,
        {FK3Vertex.core 3, FK3Vertex.core 5, FK3Vertex.x} ∪
          Finset.image FK3Vertex.z Finset.univ } : Finset (Finset (FK3Vertex k)))
  let T : Fin 4 → Finset (Finset (FK3Vertex k)) := fun i =>
    ({ Finset.image (FK3Vertex.p i) Finset.univ ∪
          {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 1, by omega⟩},
        Finset.image (FK3Vertex.p i) Finset.univ ∪
          {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩},
        Finset.image (FK3Vertex.q i) Finset.univ ∪
          {FK3Vertex.core ⟨i.1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩},
        Finset.image (FK3Vertex.q i) Finset.univ ∪
          {FK3Vertex.core ⟨i.1 + 1, by omega⟩, FK3Vertex.core ⟨i.1 + 2, by omega⟩} }
      : Finset (Finset (FK3Vertex k)))
  change (A ∪ Finset.univ.biUnion T).card = 20
  have hAcard : A.card = 4 := by
    dsimp only [A]
    apply f_k_3_card_card_four
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 1)
      simp at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 1)
      simp at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 1)
      simp at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 0)
      simp at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 0)
      simp at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core 4)
      simp at hmem
  have hTcard : ∀ i : Fin 4, (T i).card = 4 := by
    intro i
    dsimp only [T]
    apply f_k_3_card_card_four
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core ⟨i.1 + 1, by omega⟩)
      simp [Finset.mem_image] at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core ⟨i.1 + 1, by omega⟩)
      simp [Finset.mem_image] at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core ⟨i.1, by omega⟩)
      simp [Finset.mem_image] at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.p i ⟨0, by omega⟩)
      simp [Finset.mem_image] at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core ⟨i.1, by omega⟩)
      simp [Finset.mem_image] at hmem
    · intro h
      have hmem := Finset.ext_iff.mp h (FK3Vertex.core ⟨i.1, by omega⟩)
      simp [Finset.mem_image] at hmem
  have hpair : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) T := by
    intro i _ j _ hij
    change Disjoint (T i) (T j)
    rw [Finset.disjoint_iff_ne]
    intro e he f hf
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at he hf
    rcases he with rfl | rfl | rfl | rfl
    · rcases hf with rfl | rfl | rfl | rfl
      all_goals
        intro h
        have hmem := Finset.ext_iff.mp h (FK3Vertex.p i ⟨0, by omega⟩)
        simp [Finset.mem_image, hij.symm] at hmem
    · rcases hf with rfl | rfl | rfl | rfl
      all_goals
        intro h
        have hmem := Finset.ext_iff.mp h (FK3Vertex.p i ⟨0, by omega⟩)
        simp [Finset.mem_image, hij.symm] at hmem
    · rcases hf with rfl | rfl | rfl | rfl
      all_goals
        intro h
        have hmem := Finset.ext_iff.mp h (FK3Vertex.q i ⟨0, by omega⟩)
        simp [Finset.mem_image, hij.symm] at hmem
    · rcases hf with rfl | rfl | rfl | rfl
      all_goals
        intro h
        have hmem := Finset.ext_iff.mp h (FK3Vertex.q i ⟨0, by omega⟩)
        simp [Finset.mem_image, hij.symm] at hmem
  let j0 : Fin (k - 2) := ⟨0, by omega⟩
  have hpA : ∀ a ∈ A, ∀ i : Fin 4, FK3Vertex.p i j0 ∉ a := by
    intro a ha i
    dsimp only [A] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Finset.mem_image]
  have hqA : ∀ a ∈ A, ∀ i : Fin 4, FK3Vertex.q i j0 ∉ a := by
    intro a ha i
    dsimp only [A] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp [Finset.mem_image]
  have hAB : Disjoint A (Finset.univ.biUnion T) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hb
    rcases hb with ⟨i, hbi⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hbi
    rcases hbi with rfl | rfl | rfl | rfl
    · intro hab
      exact hpA a ha i ((Finset.ext_iff.mp hab (FK3Vertex.p i j0)).mpr (by simp))
    · intro hab
      exact hpA a ha i ((Finset.ext_iff.mp hab (FK3Vertex.p i j0)).mpr (by simp))
    · intro hab
      exact hqA a ha i ((Finset.ext_iff.mp hab (FK3Vertex.q i j0)).mpr (by simp))
    · intro hab
      exact hqA a ha i ((Finset.ext_iff.mp hab (FK3Vertex.q i j0)).mpr (by simp))
  calc
    (A ∪ Finset.univ.biUnion T).card
        = A.card + (Finset.univ.biUnion T).card := Finset.card_union_of_disjoint hAB
    _ = 4 + (Finset.univ.biUnion T).card := by rw [hAcard]
    _ = 4 + ∑ i ∈ Finset.univ, (T i).card := by rw [Finset.card_biUnion hpair]
    _ = 4 + ∑ _i : Fin 4, 4 := by simp [hTcard]
    _ = 20 := by norm_num
