import AFTD.Prelude
import AFTD.Kb.Tcs.AmplePairCompression
import AFTD.Kb.Tcs.AdmitsUnlabeledCompressionInto
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.AmplePairLift
import AFTD.Kb.Tcs.NotAmpleClassRepresentationFourAndUp

/-!
# ample_compression_of_projection

Topic: learning   Node: 663ea23bdec4

Provenance: original. Related work: OP-4774, IN-3779. Split extension for the second alternative of arXiv:2612.41877, Question 5.2, after the representation obstruction in OP-4584. Reuses the projection bound from not_ample_class_representation_four_and_up. See experiments 98258 and 98284 on fixing projections.

For a finite Boolean concept class C on a finite type X with decidable equality, assume C is ample. Let A be a coordinate subset and g a function from finite subsets of X to Boolean words on X. For each shattered S contained in A, every word agreeing with g(S) on A outside S must be matched on A by some member of C. For any distinct shattered subsets S and T of A, g(S) and g(T) must differ on S union T. Let d be a natural number. If every coordinate set K whose intersection with A is shattered by C and whose every pair of distinct coordinates is shattered by C has size at most d, then C admits unlabeled compression of size d with arbitrary Boolean outputs.
-/

namespace AmplePair
open AmpleBlock Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X] {C : Finset (X → Bool)}
variable {A : Finset X} {g : Finset X → X → Bool}

lemma core_table
    (hr : ∀ S ⊆ A, concept_class_shatters C S →
      ∀ w : X → Bool, (∀ i ∈ A, i ∉ S → w i = g S i) → ∃ v ∈ C, matchAt A v w)
    (hs : ∀ S ⊆ A, ∀ T ⊆ A, concept_class_shatters C S →
      concept_class_shatters C T → S ≠ T → ∃ i ∈ S ∪ T, g S i ≠ g T i) :
    Table C A ((lab C).filter (· ⊆ A)) g := by
  constructor
  · exact fun _ h => (mem_filter.mp h).2
  · intro S hh i hi j hj p q eq hp hq
    obtain ⟨sc,sa⟩ := mem_filter.mp hh
    let w : X → Bool := fun t => if t = i then p else if t = j then q else g S t
    obtain ⟨v,hv,ve⟩ := hr S sa (mem_lab.mp sc) w (by
      intro t _ nt
      by_cases ti : t = i
      · subst t
        exact (if_pos rfl).trans (hp.resolve_left nt).symm
      by_cases tj : t = j
      · subst t
        simpa [w,ti] using (hq.resolve_left nt).symm
      simp [w,ti,tj])
    refine ⟨v,hv,(ve i hi).trans (by simp [w]),(ve j hj).trans ?_⟩
    by_cases ji : j = i
    · simpa [w,ji] using eq ji.symm
    simp [w,ji]
  · intro S h T k
    obtain ⟨sc,sa⟩ := mem_filter.mp h
    obtain ⟨tc,ta⟩ := mem_filter.mp k
    exact hs S sa T ta (mem_lab.mp sc) (mem_lab.mp tc)
  · intro v hv Y ya
    let p : W X → (Y → Bool) := fun w i => w i.val
    let U := (lab C).filter (· ⊆ Y)
    have inj : Set.InjOn (fun s => p (g s)) (↑U : Set (Finset X)) := by
      intro S h T k e
      obtain ⟨sc,sy⟩ := mem_filter.mp h
      obtain ⟨tc,ty⟩ := mem_filter.mp k
      by_contra ne
      obtain ⟨i,hi,diff⟩ := hs S (sy.trans ya) T (ty.trans ya) (mem_lab.mp sc)
        (mem_lab.mp tc) ne
      exact diff (congrFun e ⟨i,union_subset sy ty hi⟩)
    have im : U.image (fun s => p (g s)) = C.image p := by
      apply eq_of_subset_of_card_le
      · intro u hu
        obtain ⟨S,hS,rfl⟩ := mem_image.mp hu
        obtain ⟨sc,sy⟩ := mem_filter.mp hS
        obtain ⟨w,hw,e⟩ := hr S (sy.trans ya) (mem_lab.mp sc) (g S) (fun _ _ _ => rfl)
        exact mem_image.mpr ⟨w,hw,funext fun i => e i (ya i.property)⟩
      rw [card_image_of_injOn inj]
      exact pajor_proj C Y
    have ev : p v ∈ U.image (fun s => p (g s)) := im.symm ▸ mem_image_of_mem p hv
    obtain ⟨S,hS,sv⟩ := mem_image.mp ev
    obtain ⟨sc,sy⟩ := mem_filter.mp hS
    exact ⟨S,mem_filter.mpr ⟨sc,sy.trans ya⟩,sy,fun i hi => congrFun sv ⟨i,hi⟩⟩

omit [Fintype X] in
lemma cross_lab {i j : X} (ne : i ≠ j) :
    Cross C i j ↔ concept_class_shatters C {i,j} := by
  constructor
  · intro h f
    obtain ⟨w,hw,wi,wj⟩ := h (f ⟨i,by simp⟩) (f ⟨j,by simp⟩)
    refine ⟨w,hw,?_⟩
    rintro ⟨k,hk⟩
    rcases mem_insert.mp hk with rfl | hk
    · exact wi
    obtain rfl := mem_singleton.mp hk
    exact wj
  · intro h p q
    obtain ⟨w,hw,e⟩ := h (fun k => if k.val = i then p else q)
    exact ⟨w,hw,by simpa using e ⟨i,by simp⟩,by simpa [Ne.symm ne] using e ⟨j,by simp⟩⟩
end
end AmplePair

theorem ample_compression_of_projection {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (ha : is_ample_class C) (A : Finset X)
    (g : Finset X → X → Bool)
    (hr : ∀ S ⊆ A, concept_class_shatters C S →
      ∀ w : X → Bool, (∀ i ∈ A, i ∉ S → w i = g S i) →
        ∃ v ∈ C, ∀ i ∈ A, v i = w i)
    (hs : ∀ S ⊆ A, ∀ T ⊆ A, concept_class_shatters C S →
      concept_class_shatters C T → S ≠ T → ∃ i ∈ S ∪ T, g S i ≠ g T i)
    (d : ℕ)
    (hd : ∀ K : Finset X, concept_class_shatters C (K ∩ A) →
      (∀ i ∈ K, ∀ j ∈ K, i ≠ j → concept_class_shatters C {i,j}) → K.card ≤ d) :
    admits_unlabeled_compression_into C d Set.univ := by
  classical
  have h := AmplePair.core_table (C := C) (A := A) (g := g) hr hs
  have key : ∀ K, AmplePair.Eligible C A ((AmpleBlock.lab C).filter (· ⊆ A)) K →
      K.card ≤ d := by
    intro K he
    have sh := (Finset.mem_filter.mp he.1).1
    apply hd K (AmpleBlock.mem_lab.mp sh)
    intro i hi j hj ne
    by_cases ia : i ∈ A
    · by_cases ja : j ∈ A
      · exact AmpleBlock.mem_lab.mp (AmpleBlock.lab_down sh
          (Finset.insert_subset (Finset.mem_inter.mpr ⟨hi,ia⟩)
            (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hj,ja⟩))))
      apply (AmplePair.cross_lab ne).mp
      intro p q
      obtain ⟨w,hw,wj,wi⟩ := he.2.2 j hj ja i hi (Ne.symm ne) q p
      exact ⟨w,hw,wi,wj⟩
    exact (AmplePair.cross_lab ne).mp (he.2.2 i hi ia j hj ne)
  obtain ⟨f,_,cov⟩ := ample_pair_compression C ha A _ g h d key
  exact ⟨f,fun _ => Set.mem_univ _,cov⟩
