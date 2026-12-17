import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.BonsaiFringeLeaf
import AFTD.Kb.Tcs.BonsaiTwoSizeDecode
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiStrictHook
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants

/-!
# bonsai_hook_next_counts

Topic: combinatorics   Node: 5c38aa10fbca

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Corollary 7.7. Auxiliary step for comparing hook moments by the sizes of omitted descendant subtrees.

Let k+m=n with 1 ≤ k ≤ m. If relabeling by e matches every ancestor row whose number of descendants on either side lies outside [k,m], equality of the m-th hook forces equality of the multiplicities of descendant subtrees of both sizes k and m.
-/

open Finset in
private theorem bonsai_outer_transport {n k m : ℕ} {A B : Fin n → Fin n → Prop}
    (hn : n=k+m) (e : Equiv.Perm (Fin n))
    (h : ∀ x, (bonsai_descendants A x).card < k ∨ m < (bonsai_descendants A x).card ∨
       (bonsai_descendants B (e x)).card < k ∨ m < (bonsai_descendants B (e x)).card →
       ∀ y, A x y ↔ B (e x) (e y)) :
    bonsai_strict_hook A m = bonsai_strict_hook B m ∧
    (univ.filter (fun x => m < (bonsai_descendants A x).card)).card =
    (univ.filter (fun x => m < (bonsai_descendants B x).card)).card := by
  classical
  have aux (x : Fin n) :
      (bonsai_descendants A x).map e.toEmbedding = bonsai_descendants B (e x) ∨
      (k ≤ (bonsai_descendants A x).card ∧ (bonsai_descendants A x).card ≤ m ∧
       k ≤ (bonsai_descendants B (e x)).card ∧ (bonsai_descendants B (e x)).card ≤ m) := by
    by_cases hh : k ≤ (bonsai_descendants A x).card ∧ (bonsai_descendants A x).card ≤ m ∧
       k ≤ (bonsai_descendants B (e x)).card ∧ (bonsai_descendants B (e x)).card ≤ m
    · exact Or.inr hh
    left
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e.toEmbedding z ∈ _ ↔ _
    rw [mem_map',bonsai_descendants_mem,bonsai_descendants_mem]
    exact h x (by omega) z
  constructor
  · unfold bonsai_strict_hook
    have hF : (univ : Finset (Fin n)).powersetCard m =
        (univ.powersetCard m).map (mapEmbedding e.toEmbedding).toEmbedding := by
      rw [← powersetCard_map,map_univ_equiv]
    conv_rhs => rw [hF,sum_map]
    apply sum_congr rfl
    intro S hS
    have hm := (mem_powersetCard.mp hS).2
    have hc : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
      ext y
      obtain ⟨z,rfl⟩ := e.surjective y
      change e.toEmbedding z ∈ _ ↔ e.toEmbedding z ∈ _
      rw [mem_compl,mem_map',mem_map',mem_compl]
    congr 2
    · apply card_equiv e
      intro x
      simp only [mem_filter,mem_univ,true_and]
      change S ⊂ _ ↔ S.map e.toEmbedding ⊂ _
      rcases aux x with he|hb
      · rw [← he,map_ssubset_map]
      · exact iff_of_false (fun hh => by have := card_lt_card hh; omega)
          (fun hh => by have ht := card_lt_card hh; rw [card_map] at ht; omega)
    · apply card_equiv e
      intro x
      simp only [mem_filter,mem_univ,true_and]
      apply not_congr
      change _ ⊂ Sᶜ ↔ _ ⊂ (S.map e.toEmbedding)ᶜ
      rw [hc]
      rcases aux x with he|hb
      · rw [← he,map_ssubset_map]
      · have hs : (Sᶜ).card = k := by rw [card_compl,Fintype.card_fin,hm]; omega
        exact iff_of_false (fun hh => by have := card_lt_card hh; omega)
          (fun hh => by have ht := card_lt_card hh; rw [card_map] at ht; omega)
  · apply card_equiv e
    intro x
    simp only [mem_filter,mem_univ,true_and]
    rcases aux x with he|hb
    · rw [← he,card_map]
    · omega

open Finset in
private theorem bonsai_large_bound {n k m : ℕ} {A : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hn : n=k+m) (hk : k ≤ m) :
    (univ.filter (fun x => m < (bonsai_descendants A x).card)).card ≤ k := by
  let U := univ.filter (fun x => m < (bonsai_descendants A x).card)
  let d (x : Fin n) := (bonsai_descendants A x).card
  have mem (x : Fin n) (h : x ∈ U) : m < d x := (mem_filter.mp h).2
  have inj : Set.InjOn d (U : Set (Fin n)) := by
    intro x hx y hy he
    have hxy : ¬ Disjoint (bonsai_descendants A x) (bonsai_descendants A y) := by
      intro hh
      have ht := card_le_univ (bonsai_descendants A x ∪ bonsai_descendants A y)
      rw [card_union_of_disjoint hh,Fintype.card_fin] at ht
      have ha := mem x hx
      have hb := mem y hy
      unfold d at ha hb
      omega
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA hxy with h|h
    · exact eq_of_subset_of_card_le h he.ge
    · exact (eq_of_subset_of_card_le h he.le).symm
  have sub : U.image d ⊆ Ioc m n := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_Ioc.mpr ⟨mem x hx, by simpa [d] using card_le_univ (bonsai_descendants A x)⟩
  have H := card_le_card sub
  rw [card_image_of_injOn inj,Nat.card_Ioc] at H
  simpa [hn] using H

theorem bonsai_hook_next_counts {n k m : ℕ} {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : n=k+m) (hk : 0 < k) (hkm : k ≤ m)
    (e : Equiv.Perm (Fin n))
    (h : ∀ x, (bonsai_descendants A x).card < k ∨ m < (bonsai_descendants A x).card ∨
       (bonsai_descendants B (e x)).card < k ∨ m < (bonsai_descendants B (e x)).card →
       ∀ y, A x y ↔ B (e x) (e y))
    (he : bonsai_hook_moment A m = bonsai_hook_moment B m) :
    bonsai_fringe_count A k = bonsai_fringe_count B k ∧
      bonsai_fringe_count A m = bonsai_fringe_count B m := by
  obtain ⟨hb,hd⟩ := bonsai_outer_transport hn e h
  rw [bonsai_hook_two_sizes hA (by omega) (by omega) (by omega),
    bonsai_hook_two_sizes hB (by omega) (by omega) (by omega),
    hb, hd,show n-m = k by omega, add_assoc, add_assoc, add_right_inj] at he
  exact bonsai_two_size_decode hk hkm (bonsai_large_bound hB hn hkm)
    (by have hp := bonsai_fringe_packing hA (k:=k) (by omega); omega)
    (by have hp := bonsai_fringe_packing hB (k:=k) (by omega); omega)
    (by intro h1; rw [h1]; exact ⟨bonsai_fringe_leaf hA,bonsai_fringe_leaf hB⟩)
    (by intro h1; rw [h1]; exact ⟨rfl,rfl⟩) he
