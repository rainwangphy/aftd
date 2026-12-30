import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapEarlySplit
import AFTD.Kb.Tcs.KneserOverlapTailProjection
import AFTD.Kb.Tcs.KneserOverlapSetMajority

/-!
# kneser_covered_endpoint_majority

Topic: combinatorics   Node: 26fac24d556a

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Walk reduction for the case of one completely covered point. Tested the class bound in experiment 94490.

Let N+1=2k+s with k,s positive. Let R be a finite family of sets of natural numbers, with every two having prefix counts summing to more than the prefix length at some prefix through N. For each member P of a family A of k-subsets of [0,N), assume P belongs to R or every (k−1)-set in its complement belongs to R. For some a<k, |A| is at most the number of k-subsets whose first 2a+1 positions contain either more than a members or at most a−s members in integer arithmetic.
-/

open Finset in
theorem kneser_covered_endpoint_majority {N k s : ℕ} (hk : 0 < k) (hs : 0 < s)
    (n : N+1 = 2*k+s) (R A : Finset (Finset ℕ))
    (hit : ∀ U ∈ R, ∀ V ∈ R, ∃ t ≤ N, t < (U ∩ range t).card + (V ∩ range t).card)
    (cover : ∀ P ∈ A, P ⊆ range N ∧ P.card = k ∧
      (P ∈ R ∨ ∀ V ⊆ range N \ P, V.card = k-1 → V ∈ R)) :
    ∃ t < k, A.card ≤ (((range N).powersetCard k).filter fun P =>
      t < (P ∩ range (2*t+1)).card ∨ (P ∩ range (2*t+1)).card+s ≤ t).card := by
  classical
  let M := range N
  let D := (M.powerset ×ˢ M.powerset).filter fun (x : Finset ℕ × Finset ℕ) =>
    (x.1 = ∅ ∧ x.2.card = k ∨ x.1.card = s ∧ x.2.card = k-1) ∧
    ∀ u ∈ x.1, ∀ v ∈ x.2, u < v
  have mem (x : Finset ℕ × Finset ℕ) : x ∈ D ↔ x.1 ⊆ M ∧ x.2 ⊆ M ∧
      (x.1 = ∅ ∧ x.2.card = k ∨ x.1.card = s ∧ x.2.card = k-1) ∧
      ∀ u ∈ x.1, ∀ v ∈ x.2, u < v := by
    simp only [D,mem_filter,mem_product,mem_powerset,and_assoc]
  let B := D.filter fun x => x.2 ∈ R
  let a (U : Finset ℕ) := if U = ∅ then k else k-1
  let p (U : Finset ℕ) := U.sup Nat.succ
  have rangeA (x) (hx : x ∈ D) : a x.1 ≤ k ∧ p x.1 ≤ N ∧ x.2 ⊆ range N ∧
      x.2.card = a x.1 ∧ ∀ i ∈ x.2, p x.1 ≤ i := by
    obtain ⟨us,vs,c,sep⟩ := (mem x).mp hx
    refine ⟨by unfold a; split <;> omega,Finset.sup_le_iff.mpr (fun u hu => mem_range.mp (us hu)),vs,?_,?_⟩
    · rcases c with ⟨e,r⟩|⟨e,r⟩
      · simp [a,e,r]
      have ne : x.1 ≠ ∅ := fun h => by rw [h,card_empty] at e; omega
      simp [a,ne,r]
    · exact fun v hv => Finset.sup_le_iff.mpr (fun u hu => sep u hu v hv)
  have full (x) (hx : x ∈ D) (U) (us : U ⊆ range N) (sz : U.card = a x.1)
      (gt : ∀ j ∈ U, p x.1 ≤ j) : (x.1,U) ∈ D := by
    obtain ⟨xs,_,c,_⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨xs,us,?_,?_⟩
    · rw [← (rangeA x hx).2.2.2.1] at sz
      simpa only [sz] using c
    · exact fun u hu v hv => (show Nat.succ u ≤ p x.1 from le_sup hu).trans (gt v hv)
  obtain ⟨t,ht,major⟩ := kneser_overlap_set_majority hk (show 2*k ≤ N by omega)
    D B (filter_subset _ _) p a rangeA full
    (fun x hx y hy => hit _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2)
  have project := kneser_overlap_tail_projection N k s hk hs n D
    (fun x hx => (mem x).mp hx) t ht
  refine ⟨t,ht,le_trans ?_ (major.trans project)⟩
  let f (x : Finset ℕ × Finset ℕ) := if x.1 = ∅ then x.2 else M \ (x.1 ∪ x.2)
  have included : A ⊆ B.image f := by
    intro P hp
    obtain ⟨ps,sz,r⟩ := cover P hp
    rcases r with red|blue
    · refine mem_image.mpr ⟨(∅,P),mem_filter.mpr ⟨(mem _).mpr
        ⟨empty_subset _,ps,Or.inl ⟨rfl,sz⟩,by simp⟩,red⟩,?_⟩
      simp [f]
    have count : (M \ P).card = k+s-1 := by
      rw [card_sdiff_of_subset ps,card_range,sz]
      omega
    obtain ⟨U,V,uv,su,sep⟩ := kneser_overlap_early_split (M \ P) s (by omega)
    have sub : U ∪ V ⊆ M \ P := uv.subset
    have u : U ⊆ M \ P := Subset.trans subset_union_left sub
    have v : V ⊆ M \ P := Subset.trans subset_union_right sub
    have dis : Disjoint U V := disjoint_left.mpr (fun i hi hv => Nat.lt_irrefl i (sep i hi i hv))
    have sv : V.card = k-1 := by
      rw [← uv,card_union_of_disjoint dis,su] at count
      omega
    have ne : U ≠ ∅ := fun h => by rw [h,card_empty] at su; omega
    refine mem_image.mpr ⟨(U,V),mem_filter.mpr ⟨(mem _).mpr
      ⟨Subset.trans u sdiff_subset,Subset.trans v sdiff_subset,Or.inr ⟨su,sv⟩,sep⟩,
      blue V v sv⟩,?_⟩
    simp only [f,if_neg ne,uv]
    exact Finset.sdiff_sdiff_eq_self ps
  exact (card_le_card included).trans card_image_le
