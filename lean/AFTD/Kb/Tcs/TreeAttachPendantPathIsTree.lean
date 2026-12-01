import AFTD.Prelude
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry

/-!
# tree_attach_pendant_path_is_tree

Topic: graphs   Node: fa43a96083e6

Provenance: helper lemma. For the eligible pendant arm splice in OP-2436.

Attaching a pendant path to a finite tree gives another tree.
-/

theorem tree_attach_pendant_path_is_tree {C : Type*} [Fintype C] (q : ℕ) (G : SimpleGraph C) (hG : G.IsTree) (r : C) : (tree_attach_pendant_path q G r).IsTree := by
  classical
  let S := tree_attach_pendant_path q G r
  have hc : S.Connected := (tree_attach_pendant_path_geometry q G hG.connected r).1
  let parent (i : Fin q) : Fin q ⊕ C :=
    if i.val=0 then .inr r else .inl ⟨i.val-1,by have := i.isLt; omega⟩
  let E (i : Fin q) : Sym2 (Fin q ⊕ C) := s(.inl i,parent i)
  let core := G.edgeFinset.image (Sym2.map (Sum.inr : C → Fin q ⊕ C))
  let extra := Finset.univ.image E
  have hpar (i j : Fin q) (h : j.val+1=i.val) : parent i=.inl j := by
    have hn : i.val≠0 := by omega
    simp [parent,hn,Fin.ext_iff,show i.val-1=j.val by omega]
  have he (i : Fin q) : E i∈extra := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have sub : S.edgeFinset ⊆ core ∪ extra := by
    intro e h
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet] at h
      rcases x with i|u <;> rcases y with j|w
      · change i.val+1=j.val ∨ j.val+1=i.val at h
        apply Finset.mem_union_right
        rcases h with hj|hi
        · simpa only [E,hpar j i hj,Sym2.eq_swap] using he j
        · simpa only [E,hpar i j hi] using he i
      · obtain ⟨hi,rfl⟩ : i.val=0 ∧ w=r := h
        exact Finset.mem_union_right _ (by simpa [E,parent,hi] using he i)
      · obtain ⟨hj,rfl⟩ : j.val=0 ∧ u=r := h
        apply Finset.mem_union_right
        simpa only [E,parent,hj,if_true,Sym2.eq_swap] using he j
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨s(u,w),SimpleGraph.mem_edgeFinset.mpr (show G.Adj u w from h),rfl⟩
  have emax : S.edgeFinset.card ≤ G.edgeFinset.card + q := by
    apply (Finset.card_le_card sub).trans
    apply (Finset.card_union_le core extra).trans
    exact Nat.add_le_add Finset.card_image_le (by simpa using (Finset.card_image_le (s := Finset.univ) (f := E)))
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨hc,le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hcG := hG.card_edgeFinset
  rw [Nat.card_eq_fintype_card,← S.edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin]
  omega
