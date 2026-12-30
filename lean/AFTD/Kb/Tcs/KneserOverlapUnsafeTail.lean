import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapEarlySplit

/-!
# kneser_overlap_unsafe_tail

Topic: combinatorics   Node: e01eaf864484

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Injective assignment to missing sets in the two-layer reduction.

For N+1=2k+s with k positive, let R be a shifted family on [0,N). Consider the rejected (k−1)-sets outside some k-set P. Suppose some exist and each meets [0,s]. Then one rejected W gives [0,N) minus P as the union of [0,s) and W.
-/

open Finset in
theorem kneser_overlap_unsafe_tail {N k s : ℕ} (hk : 0 < k) (n : N+1 = 2*k+s)
    (R : Finset (Finset ℕ))
    (shift : ∀ U ∈ R, ∀ T ⊆ range N, T.card = U.card →
      (∀ j ≤ N, (U ∩ range j).card ≤ (T ∩ range j).card) → T ∈ R)
    (P : Finset ℕ) (ps : P ⊆ range N) (sz : P.card = k)
    (unsafeP : ∃ V ⊆ range N \ P, V.card = k-1 ∧ V ∉ R)
    (first : ∀ V ⊆ range N \ P, V.card = k-1 → V ∉ R →
      ∃ i ∈ V, i ≤ s) :
    ∃ W ⊆ range N \ P, W.card = k-1 ∧ W ∉ R ∧ range N \ P = range s ∪ W := by
  classical
  let M := range N \ P
  have cnt : M.card = k-1+s := by
    unfold M
    rw [card_sdiff_of_subset ps,card_range,sz]
    omega
  obtain ⟨U,W,eq,su,ord⟩ := kneser_overlap_early_split M s (by omega)
  have sub : W ⊆ M := Subset.trans subset_union_right eq.subset
  have dj : Disjoint U W := disjoint_left.mpr (fun i hi h => Nat.lt_irrefl _ (ord i hi i h))
  have sw : W.card = k-1 := by rw [← eq,card_union_of_disjoint dj,su] at cnt; omega
  have no : W ∉ R := by
    intro h
    obtain ⟨V,vs,sv,nv⟩ := unsafeP
    apply nv
    refine shift _ h V (Subset.trans vs sdiff_subset) (by omega) ?_
    intro j hj
    have wd := card_sdiff_add_card_inter W (range j)
    have vd := card_sdiff_add_card_inter V (range j)
    by_cases sm : U ⊆ range j
    · have le : V \ range j ⊆ W \ range j := by
        intro i hi
        obtain ⟨iv,out⟩ := mem_sdiff.mp hi
        have uv : i ∈ U ∪ W := eq.symm ▸ (show i ∈ M from vs iv)
        exact mem_sdiff.mpr ⟨(mem_union.mp uv).resolve_left (fun h => out (sm h)),out⟩
      have := card_le_card le
      omega
    obtain ⟨u,hu,nu⟩ := not_subset.mp sm
    have e : W ∩ range j = ∅ := by
      apply disjoint_iff_inter_eq_empty.mp
      exact disjoint_left.mpr (fun i hi h =>
        nu (mem_range.mpr ((ord u hu i hi).trans (mem_range.mp h))))
    simp [e]
  obtain ⟨i,hi,le⟩ := first W sub sw no
  have us : U ⊆ range s := fun u hu => mem_range.mpr ((ord u hu i hi).trans_le le)
  have same := eq_of_subset_of_card_le us (by rw [card_range,su])
  exact ⟨W,sub,sw,no,by rw [← same]; exact eq.symm⟩
