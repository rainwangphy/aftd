import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapCoreShift

/-!
# kneser_overlap_core_reduction

Topic: combinatorics   Node: 6dce81c86b28

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Balanced matching after shifting, complementary pairs on the final even block. Experiment 94778.

Let N=2(k+1)+s, V be the last 2(k+1) positions and W be V without its first position s. Let X be a right-shifted family of (k+1)-sets outside H, and Y all (k+1)-sets outside H disjoint from some member of X. Let D be the (k+1)-sets outside H meeting the first s positions. Extend the W-trace of each A in D to a k-set f(A) of W in any manner. Let S be the k-sets T in W for which T together with s belongs to X. Then the size of X plus the number of A in D with f(A) disjoint from some member of S is at most the size of Y plus the number of members of H contained in V plus the number of A in D with f(A) in S.
-/

open Finset in
theorem kneser_overlap_core_reduction {s k N : ℕ} (n : N = 2*(k+1)+s)
    (H X : Finset (Finset ℕ))
    (unif : ∀ A ∈ X, A ⊆ range N ∧ A.card = k+1)
    (out : ∀ A ∈ X, A ∉ H)
    (shift : ∀ A ∈ X, ∀ B ⊆ range N, B.card = A.card →
      (∀ j ≤ N, (B ∩ range j).card ≤ (A ∩ range j).card) → B ∈ X)
    (f : Finset ℕ → Finset ℕ) :
    let V := range N \ range s
    let W := V.erase s
    let G := (range N).powersetCard (k+1) \ H
    let Y := G.filter fun A => ∃ B ∈ X, Disjoint A B
    let D := G.filter fun A => ¬ A ⊆ V
    let S := (W.powersetCard k).filter fun T => insert s T ∈ X
    (∀ A ∈ D, f A ∈ W.powersetCard k ∧ A ∩ W ⊆ f A) →
    X.card + (D.filter fun A => ∃ T ∈ S, Disjoint (f A) T).card ≤
      Y.card + (H.filter fun A => A ⊆ V).card + (D.filter fun A => f A ∈ S).card := by
  classical
  intro V W G Y D S extn
  have vs : s ∈ V := mem_sdiff.mpr ⟨mem_range.mpr (by omega),
    fun h => (lt_irrefl s) (mem_range.mp h)⟩
  have vc : V.card = 2*(k+1) := by
    unfold V
    rw [card_sdiff_of_subset (range_mono (by omega : s ≤ N)),card_range,card_range]
    omega
  have wc : W.card = 2*k+1 := by
    unfold W
    rw [card_erase_of_mem vs,vc]
    omega
  have mv := kneser_overlap_core_shift s X unif shift
  let I (A : Finset ℕ) := A ⊆ V
  have onV : (X.filter I).card ≤ (H.filter I).card + (Y.filter I).card := by
    refine le_trans ?_ (card_union_le _ _)
    apply card_le_card_of_injOn (fun A => V \ A)
    · intro A a
      obtain ⟨m,l⟩ := mem_filter.mp a
      have q : V \ A ⊆ V := sdiff_subset
      by_cases h : V \ A ∈ H
      · exact mem_union_left _ (mem_filter.mpr ⟨h,q⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr
        ⟨mem_powersetCard.mpr ⟨Subset.trans q sdiff_subset,?_⟩,h⟩,
        A,m,sdiff_disjoint⟩,q⟩)
      rw [card_sdiff_of_subset (show A ⊆ V from l),vc,(unif A m).2]
      omega
    · intro A a B b e
      exact (Finset.sdiff_sdiff_eq_self (show A ⊆ V from (mem_filter.mp a).2)).symm.trans
        ((congrArg (fun T => V \ T) e).trans
          (Finset.sdiff_sdiff_eq_self (show B ⊆ V from (mem_filter.mp b).2)))
  have src : (X.filter fun A => ¬I A).card ≤ (D.filter fun A => f A ∈ S).card := by
    apply card_le_card
    intro A a
    obtain ⟨m,h⟩ := mem_filter.mp a
    have d : A ∈ D := mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨mem_powersetCard.mpr (unif A m),out A m⟩,h⟩
    obtain ⟨t,g⟩ := extn A d
    obtain ⟨u,c⟩ := mem_powersetCard.mp t
    have ns : s ∉ f A := fun e => (mem_erase.mp (u e)).1 rfl
    refine mem_filter.mpr ⟨d,mem_filter.mpr ⟨t,mv A m _ ?_ ?_ ?_⟩⟩
    · exact insert_subset vs (Subset.trans u (erase_subset _ _))
    · rw [card_insert_of_notMem ns,c]
    · exact Subset.trans g (subset_insert _ _)
  have tgt : (D.filter fun A => ∃ T ∈ S, Disjoint (f A) T).card ≤
      (Y.filter fun A => ¬I A).card := by
    apply card_le_card
    intro A a
    obtain ⟨d,T,t,h⟩ := mem_filter.mp a
    obtain ⟨u,v⟩ := mem_filter.mp d
    obtain ⟨l,r⟩ := extn A d
    obtain ⟨q,z⟩ := mem_filter.mp t
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨u,W \ f A,
      mv _ z _ (Subset.trans sdiff_subset (erase_subset _ _)) ?_ ?_,?_⟩,v⟩
    · rw [card_sdiff_of_subset (mem_powersetCard.mp l).1,wc,(mem_powersetCard.mp l).2]
      omega
    · intro i hi
      obtain ⟨ins,iw⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨iw,disjoint_right.mp h
        ((mem_insert.mp ins).resolve_left (mem_erase.mp iw).1)⟩
    · exact disjoint_left.mpr fun i ai wi =>
        (mem_sdiff.mp wi).2 (r (mem_inter.mpr ⟨ai,(mem_sdiff.mp wi).1⟩))
  have xp := card_filter_add_card_filter_not (s := X) I
  have yp := card_filter_add_card_filter_not (s := Y) I
  change X.card + _ ≤ Y.card + (H.filter I).card + _
  omega
