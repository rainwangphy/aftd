import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseBilateralPacking
import AFTD.Kb.GameTheoryEconomics.MmsSparseProposals

/-!
# mms_sparse_permutation

Topic: fair_division   Node: 910fafc708e1

Provenance: original. Related work: OP-4106, IN-2760. Proposed step to handle one universally wanted good in each class by choosing a permutation of labels before assigning the remaining goods. See state/campaigns/subadditive_half_mms/permutation.md and the singleton comparison in https://www.sciopen.com/article/10.3934/math.2026798 .

There exists a positive integer D such that the following holds for n at least D and D s at most n. Let the entries of an n by n array be subsets of m goods, disjoint within each row and within each column. Each good occurs in at most s rows. Each cell has a monotone predicate on subsets of the goods that accepts at least one side of every cut of that cell. Then one can select one cell per row and per column and an accepted subset of each selected cell, with all these subsets pairwise disjoint.
-/

open Finset in
theorem mms_sparse_permutation :
    ∃ D : ℕ, 0 < D ∧ ∀ (m n s : ℕ), D ≤ n → D * s ≤ n →
      ∀ (C : Fin n → Fin n → Finset (Fin m))
        (W : Fin n → Fin n → Finset (Fin m) → Prop),
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) →
      (∀ j, Pairwise fun i k => Disjoint (C i j) (C k j)) →
      (∀ e, (univ.filter fun i => ∃ j, e ∈ C i j).card ≤ s) →
      (∀ i j S T, S ⊆ T → W i j S → W i j T) →
      (∀ i j S, W i j (C i j ∩ S) ∨ W i j (C i j \ S)) →
      ∃ (σ : Equiv.Perm (Fin n)) (A : Fin n → Finset (Fin m)),
        (∀ i, A i ⊆ C i (σ i) ∧ W i (σ i) (A i)) ∧
          Pairwise fun i j => Disjoint (A i) (A j) := by
  classical
  refine ⟨10000000000000000000000, by decide, ?_⟩
  intro m n s hn hs C W rows cols sparse mono cut
  let pick {X : Type} (f : Fin n → Fin n → X) (v : Fin (n+n)) (k : Fin n) :=
    Sum.elim (fun i => f i k) (fun j => f k j) (finSumFinEquiv.symm v)
  have l {X : Type} (f : Fin n → Fin n → X) (i k : Fin n) :
      pick f (MmsProposals.row i) k = f i k := by
    unfold pick MmsProposals.row
    rw [Equiv.symm_apply_apply]
    rfl
  have r {X : Type} (f : Fin n → Fin n → X) (i k : Fin n) :
      pick f (MmsProposals.col i) k = f k i := by
    unfold pick MmsProposals.col
    rw [Equiv.symm_apply_apply]
    rfl
  have both (v : Fin (n+n)) : (∃ i, v = MmsProposals.row i) ∨ (∃ j, v = MmsProposals.col j) := by
    obtain ⟨i|j,e⟩ := finSumFinEquiv.surjective v
    · exact .inl ⟨i,e.symm⟩
    · exact .inr ⟨j,e.symm⟩
  have dis (v) : Pairwise fun i j => Disjoint (pick C v i) (pick C v j) := by
    rcases both v with ⟨i,rfl⟩|⟨j,rfl⟩
    · simpa only [l] using rows i
    · simpa only [r] using cols j
  have mon (v k) (S U : Finset (Fin m)) (h : S ⊆ U) : pick W v k S → pick W v k U := by
    rcases both v with ⟨i,rfl⟩|⟨j,rfl⟩
    · simpa only [l] using mono i k S U h
    · simpa only [r] using mono k j S U h
  have win (v k S) : pick W v k (pick C v k ∩ S) ∨ pick W v k (pick C v k \ S) := by
    rcases both v with ⟨i,rfl⟩|⟨j,rfl⟩
    · simpa only [l] using cut i k S
    · simpa only [r] using cut k j S
  have sp (e : Fin m) : (univ.filter fun v => ∃ k, e ∈ pick C v k).card ≤ 2*s := by
    let I := univ.filter fun i => ∃ j, e ∈ C i j
    have size : I.card ≤ s := sparse e
    have rowhit (i : Fin n) : ∃ j, (∃ k, e ∈ C i k) → e ∈ C i j := by
      by_cases h : ∃ k, e ∈ C i k
      · exact ⟨_,fun _ => h.choose_spec⟩
      · exact ⟨i,fun a => (h a).elim⟩
    choose f hf using rowhit
    let J := I.image fun i => MmsProposals.col (f i)
    have sub : (univ.filter fun v => ∃ k, e ∈ pick C v k) ⊆ (I.image MmsProposals.row) ∪ J := by
      intro v hv
      obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
      rcases both v with ⟨i,rfl⟩|⟨j,rfl⟩
      · rw [l] at hk
        exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,k,hk⟩,rfl⟩)
      · rw [r] at hk
        have eq : f k = j := by
          by_contra a
          exact disjoint_left.mp (rows k a) (hf k ⟨j,hk⟩) hk
        exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,j,hk⟩,congrArg _ eq⟩)
    rw [two_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add (card_image_le.trans size) (card_image_le.trans size)))
  obtain ⟨σ,A,hA,hD⟩ := mms_sparse_bilateral_packing hn hs (pick C) (pick W) dis sp mon win
  exact ⟨σ,A,fun i => by simpa only [l,r,or_self] using hA i,hD⟩
