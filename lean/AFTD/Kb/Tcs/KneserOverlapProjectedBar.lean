import AFTD.Prelude

/-!
# kneser_overlap_projected_bar

Topic: combinatorics   Node: 9b5bfbd6392e

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Fixed section weights from the projection of kneser_overlap_prefix_energy.

On a set W of size 2k+1 take a family B of subsets closed upward to size k+m. For any C of size k+t with t at most m, some member of B meets C in fewer than m elements if and only if the complement of C is contained in a member of B of size min(|W|,k+m−t).
-/

open Finset in
theorem kneser_overlap_projected_bar {k m t : ℕ} (W : Finset ℕ)
    (cw : W.card = 2*k+1) (B : Finset (Finset ℕ))
    (sub : ∀ A ∈ B, A ⊆ W)
    (up : ∀ A ∈ B, ∀ D ⊆ W, A ⊆ D → D.card ≤ k+m → D ∈ B)
    (C : Finset ℕ) (hc : C ⊆ W) (cc : C.card = k+t) (ht : t ≤ m) :
    (∃ A ∈ B, (A ∩ C).card < m) ↔
      ∃ D ∈ B, D.card = min W.card (k+m-t) ∧ W \ C ⊆ D := by
  constructor
  · rintro ⟨A,hA,h⟩
    let Z := A ∪ (W \ C)
    have z : Z ⊆ W := union_subset (sub _ hA) sdiff_subset
    have eq : Z ∪ C = W := by
      apply Subset.antisymm (union_subset z hc)
      intro u hu
      by_cases y : u ∈ C
      · exact mem_union_right _ y
      exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hu,y⟩))
    have e : Z ∩ C = A ∩ C := by ext u; simp [Z]; tauto
    have size := card_union_add_card_inter Z C
    rw [eq,e,cw,cc] at size
    have lim := card_le_card z
    obtain ⟨D,zd,dw,sz⟩ := exists_subsuperset_card_eq z
      (show Z.card ≤ min W.card (k+m-t) by omega) (min_le_left _ _)
    exact ⟨D,up _ hA D dw (Subset.trans subset_union_left zd) (by omega),
      sz,Subset.trans subset_union_right zd⟩
  rintro ⟨D,hd,sz,subd⟩
  have eq : D ∪ C = W := by
    apply Subset.antisymm (union_subset (sub _ hd) hc)
    intro u hu
    by_cases y : u ∈ C
    · exact mem_union_right _ y
    exact mem_union_left _ (subd (mem_sdiff.mpr ⟨hu,y⟩))
  have size := card_union_add_card_inter D C
  rw [eq,cw,cc] at size
  exact ⟨D,hd,by omega⟩
