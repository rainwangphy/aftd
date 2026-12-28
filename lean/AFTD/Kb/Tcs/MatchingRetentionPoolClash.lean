import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionPoolWitness

/-!
# matching_retention_pool_clash

Topic: combinatorics   Node: 3ed12d6efe11

Provenance: helper lemma. OP-4566. Deterministic incompatibility step for consecutive slots of the proposed odd cover in matching_retention_odd_cover_exists.

In a scheme with blocks of size 2k and pools of 2q−1 labels, consider two nonempty sets avoiding the pivot, with disjoint guards and disjoint q-element partner lists from their pivot pools. Suppose the pivot and all designated exterior centers have disjoint pool neighborhoods. Assume the stated local mask conditions Ordinary and Center, and that each set uses strictly less than half of k outside the pivot, its centers and its partner list. Adding both sets to any extension of the base family on p(q+1)+q blocks creates a matching of size p+1 after deleting the pivot.
-/

namespace Retain.Pool.Scheme
open Finset

variable {V ι : Type} [DecidableEq V] [DecidableEq ι] [Fintype V] [Fintype ι]
  {k q p : ℕ} (B : Scheme V ι k q)

/-- Discard labels D. Every possible residual tie lies in C, and the
neighborhoods of C and z are pairwise disjoint. Hence no tie has a
spoiler, and no tie's pool meets the discarded labels. -/
lemma pack_after_discard {X : Finset V} {D C : Finset ι} {z : ι}
    {I : ι → Finset ι}
    (hI : ∀ i M, insert i (B.pool i M) ⊆ I i)
    (hg : ((insert z C : Finset ι) : Set ι).PairwiseDisjoint I)
    (hz : z ∈ D) (hd : D ⊆ I z)
    (hc : (univ \ D).card = p * (q+1))
    (hm : ∀ i ∉ D, k ≤ (B.mask X i).card ∧
      ((B.mask X i).card = k → i ∈ C)) :
    Pack B.old X p := by
  let A := (univ : Finset ι) \ D
  let Y := B.cut X A
  have ha : B.active Y = A := by
    ext i
    rw [B.mem_active]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := card_pos.mp (B.positive.trans_le h)
      obtain ⟨hu,hi⟩ := mem_inter.mp hx
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp (mem_inter.mp hu).2
      by_cases he : i = j
      · exact he.symm ▸ hj
      · exact (disjoint_left.mp (B.apart i j he) hi hxj).elim
    · intro hi
      have he : B.mask Y i = B.mask X i := B.mask_cut hi
      rw [he]
      exact (hm i (mem_sdiff.mp hi).2).1
  let T := univ.filter fun i => (B.mask Y i).card = k
  have ht : ∀ i, i ∈ T ↔ (B.mask Y i).card = k := by simp [T]
  have loc : ∀ i ∈ T, i ≠ z ∧ i ∈ insert z C := by
    intro i hi
    have he := (ht i).mp hi
    have hiA : i ∈ A := by
      rw [← ha]
      exact B.mem_active.mpr he.ge
    have hn := (mem_sdiff.mp hiA).2
    have eq : B.mask Y i = B.mask X i := B.mask_cut hiA
    rw [eq] at he
    exact ⟨fun h => hn (h.symm ▸ hz),mem_insert_of_mem ((hm i hn).2 he)⟩
  have hcard : (B.active Y).card = p * (q+1) := by rw [ha]; exact hc
  refine grow (B.pack_sparse (r := 0) hcard ht ?_ ?_) inter_subset_left
  · intro i hi j hj
    obtain ⟨hj,hpos⟩ := mem_filter.mp hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    have sep : Disjoint (I i) (I j) := hg (loc i hi).2 (loc j hj).2 hne.symm
    exact (disjoint_left.mp sep (hI i (B.mask Y i) (mem_insert_of_mem hxi))
      (hI j (B.mask Y j) hxj)).elim
  · intro i hi
    have sep : Disjoint (I i) (I z) := hg (loc i hi).2 (mem_insert_self _ _) (loc i hi).1
    have hs : B.demand Y i ⊆ B.active Y := by
      rw [ha]
      intro x hx
      refine mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩
      exact disjoint_left.mp sep (hI i (B.mask Y i) (mem_insert_of_mem hx)) (hd h)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hs,card_empty,Nat.mul_zero]
    have := B.capacity i (B.mask Y i)
    omega

def residual (v : V) (e f : Finset V) := ((univ : Finset V).erase v \ e) \ f

/-- The deterministic obstruction from two promotions. The exceptional
labels C may be the union of the two full-center sets. -/
theorem clash {H : Finset (Finset V)} {v : V} {e f : Finset V}
    {z : ι} {I : ι → Finset ι} {C P Q : Finset ι}
    (hm : Fintype.card ι = p * (q+1) + q) (hold : B.old ⊆ H)
    (he : e.Nonempty) (hf : f.Nonempty) (hve : v ∉ e) (hvf : v ∉ f)
    (hef : Disjoint e f)
    (hp : P.card = q) (hq : Q.card = q) (hpq : Disjoint P Q)
    (hnear : P ∪ Q ⊆ (I z).erase z)
    (hI : ∀ i M, insert i (B.pool i M) ⊆ I i)
    (hg : ((insert z C : Finset ι) : Set ι).PairwiseDisjoint I)
    (hres : ∀ i ∉ insert z (P ∪ Q), k ≤ (B.mask (residual v e f) i).card ∧
      ((B.mask (residual v e f) i).card = k → i ∈ C)) :
    Pack (insert e (insert f H)) (univ.erase v) (p+1) := by
  let D := insert z (P ∪ Q)
  have hz : z ∈ D := mem_insert_self _ _
  have hnot : z ∉ P ∪ Q := fun h => (mem_erase.mp (hnear h)).1 rfl
  have hd : D ⊆ I z := insert_subset
    (hI z ∅ (mem_insert_self _ _)) (hnear.trans (erase_subset _ _))
  have hcount := card_sdiff_add_card_eq_card (subset_univ D)
  have hsize : D.card = q+q+1 := by
    unfold D
    rw [card_insert_of_notMem hnot,card_union_of_disjoint hpq,hp,hq]
  rw [hsize,card_univ,hm] at hcount
  have hpos : 1 ≤ p := by
    by_contra h
    have heq : p = 0 := by omega
    rw [heq,Nat.zero_mul] at hcount
    omega
  have hleft : (univ \ D).card = (p-1) * (q+1) := by
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have hpack := B.pack_after_discard (X := residual v e f) hI hg hz hd hleft hres
  let J := insert e (insert f H)
  have hJ : Pack J (residual v e f) (p-1) :=
    change_edges hpack (fun _ h _ => mem_insert_of_mem (mem_insert_of_mem (hold h)))
  have he' : e ⊆ (univ : Finset V).erase v := by
    intro a ha
    exact mem_erase.mpr ⟨fun h => hve (h ▸ ha),mem_univ _⟩
  have hf' : f ⊆ (univ : Finset V).erase v \ e := by
    refine subset_sdiff.mpr ⟨?_,hef.symm⟩
    intro a ha
    exact mem_erase.mpr ⟨fun h => hvf (h ▸ ha),mem_univ _⟩
  have h₁ := extend (show f ∈ J from mem_insert_of_mem (mem_insert_self _ _)) hf hf' hJ
  rw [Nat.sub_add_cancel hpos] at h₁
  exact extend (show e ∈ J from mem_insert_self _ _) he he' h₁

/-- Off the two center sets, adjacent slots are both transformed or one
uses the other slot's mask unchanged. -/
def Ordinary (X Y Z W : Finset V) : Prop :=
  (X ⊆ Z ∧ Y ⊆ W ∧ Disjoint Z W) ∨
  (Z = W ∧ ((X ⊆ Z ∧ Disjoint Y W) ∨ (Disjoint X Z ∧ Y ⊆ W)))

lemma ordinary_disjoint {X Y Z W : Finset V} (h : Ordinary X Y Z W) : Disjoint X Y := by
  rcases h with ⟨hx,hy,h⟩ | ⟨rfl,h⟩
  · exact Disjoint.mono hx hy h
  · rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact (Disjoint.mono_right hx hy).symm
    · exact Disjoint.mono_right hy hx

/-- At a full center the center mask A covers the complement of Z.
Both witnesses avoid their own masks. The neighbor has a spare-size bound. -/
def Center (k : ℕ) (L X Y A Z : Finset V) : Prop :=
  L ⊆ A ∪ Z ∧ Disjoint X A ∧ Disjoint Y Z ∧ Y.card + Z.card ≤ k

lemma center_bound {L X Y A Z : Finset V} (hx : X ⊆ L) (h : Center k L X Y A Z) :
    Disjoint X Y ∧ X.card + Y.card ≤ k := by
  obtain ⟨hcover,ha,hz,hc⟩ := h
  have hs : X ⊆ Z := fun _ h => (mem_union.mp (hcover (hx h))).resolve_left
    (disjoint_left.mp ha h)
  have := card_le_card hs
  exact ⟨(Disjoint.mono_right hs hz).symm,by omega⟩

lemma residual_count {z i : ι} {v : V} {e f : Finset V}
    (hv : v ∈ B.part z) (hi : i ≠ z) (hd : Disjoint e f) :
    (B.mask (residual v e f) i).card +
      ((B.mask e i).card + (B.mask f i).card) = 2*k := by
  have hr : residual v e f = univ \ insert v (e ∪ f) := by
    ext a
    simp only [residual,mem_erase,mem_univ,mem_sdiff,mem_insert,mem_union]
    tauto
  have hu : B.mask (e ∪ f) i = B.mask e i ∪ B.mask f i := by
    ext a
    simp only [mask,mem_inter,mem_union]
    tauto
  have h := B.complement_sum (insert v (e ∪ f)) i
  rw [B.mask_insert_off hv hi,hu,card_union_of_disjoint (B.mask_disjoint hd i)] at h
  rwa [hr]

/-- Turn the three local arrangements of masks into the global
disjointness and residual cardinality hypotheses of clash. -/
lemma clash_masks {z : ι} {v : V} {e f : Finset V}
    {P Q F G : Finset ι} {Z W : ι → Finset V}
    (hparts : ∀ a, ∃ i, a ∈ B.part i) (hv : v ∈ B.part z)
    (hguard : Disjoint (B.mask e z) (B.mask f z))
    (he : ∀ i, i ≠ z → i ∉ F → i ∉ P → 2*(B.mask e i).card < k)
    (hf : ∀ i, i ≠ z → i ∉ G → i ∉ Q → 2*(B.mask f i).card < k)
    (ho : ∀ i, i ≠ z → i ∉ F ∪ G →
      Ordinary (B.mask e i) (B.mask f i) (Z i) (W i))
    (hc : ∀ i, i ≠ z → i ∈ F ∪ G →
      Center k (B.part i) (B.mask e i) (B.mask f i) (Z i) (W i) ∨
      Center k (B.part i) (B.mask f i) (B.mask e i) (W i) (Z i)) :
    Disjoint e f ∧ ∀ i ∉ insert z (P ∪ Q), k ≤ (B.mask (residual v e f) i).card ∧
      ((B.mask (residual v e f) i).card = k → i ∈ F ∪ G) := by
  have hcenter : ∀ i, i ≠ z → i ∈ F ∪ G →
      Disjoint (B.mask e i) (B.mask f i) ∧ (B.mask e i).card + (B.mask f i).card ≤ k := by
    intro i hi h
    rcases hc i hi h with h₁ | h₂
    · exact center_bound (show B.mask e i ⊆ B.part i from inter_subset_right) h₁
    · obtain ⟨hd,hl⟩ := center_bound (show B.mask f i ⊆ B.part i from inter_subset_right) h₂
      exact ⟨hd.symm,by omega⟩
  have hd : Disjoint e f := by
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨i,hi⟩ := hparts a
    have sep : Disjoint (B.mask e i) (B.mask f i) := by
      by_cases hiz : i = z
      · subst i
        exact hguard
      by_cases hs : i ∈ F ∪ G
      · exact (hcenter i hiz hs).1
      · exact ordinary_disjoint (ho i hiz hs)
    exact disjoint_left.mp sep (mem_inter.mpr ⟨ha,hi⟩) (mem_inter.mpr ⟨hb,hi⟩)
  refine ⟨hd,?_⟩
  intro i hi
  have hiz : i ≠ z := fun h => hi (mem_insert.mpr (Or.inl h))
  have hcnt := B.residual_count hv hiz hd
  by_cases hs : i ∈ F ∪ G
  · have := (hcenter i hiz hs).2
    exact ⟨by omega,fun _ => hs⟩
  · have hn : i ∉ P ∪ Q := fun h => hi (mem_insert_of_mem h)
    have h₁ := he i hiz (fun h => hs (mem_union_left _ h)) (fun h => hn (mem_union_left _ h))
    have h₂ := hf i hiz (fun h => hs (mem_union_right _ h)) (fun h => hn (mem_union_right _ h))
    exact ⟨by omega,fun h => False.elim (by omega)⟩

end Retain.Pool.Scheme

open Finset Retain Retain.Pool Retain.Pool.Scheme in
theorem matching_retention_pool_clash {V ι : Type} [DecidableEq V] [DecidableEq ι]
    [Fintype ι] [Fintype V] {k q p : ℕ} (B : Scheme V ι k q)
    {H : Finset (Finset V)} {v : V} {e f : Finset V} {z : ι}
    {I : ι → Finset ι} {P Q F G : Finset ι} {Z W : ι → Finset V}
    (hm : Fintype.card ι = p * (q+1) + q) (hold : B.old ⊆ H)
    (hparts : ∀ a, ∃ i, a ∈ B.part i) (hv : v ∈ B.part z)
    (he : e.Nonempty) (hf : f.Nonempty) (hve : v ∉ e) (hvf : v ∉ f)
    (hguard : Disjoint (B.mask e z) (B.mask f z))
    (hp : P.card = q) (hq : Q.card = q) (hpq : Disjoint P Q)
    (hP : P ⊆ B.pool z (insert v (B.mask e z)))
    (hQ : Q ⊆ B.pool z (insert v (B.mask f z)))
    (hI : ∀ i M, insert i (B.pool i M) ⊆ I i)
    (hg : ((insert z (F ∪ G) : Finset ι) : Set ι).PairwiseDisjoint I)
    (heSmall : ∀ i, i ≠ z → i ∉ F → i ∉ P → 2*(B.mask e i).card < k)
    (hfSmall : ∀ i, i ≠ z → i ∉ G → i ∉ Q → 2*(B.mask f i).card < k)
    (ho : ∀ i, i ≠ z → i ∉ F ∪ G →
      Ordinary (B.mask e i) (B.mask f i) (Z i) (W i))
    (hc : ∀ i, i ≠ z → i ∈ F ∪ G →
      Center k (B.part i) (B.mask e i) (B.mask f i) (Z i) (W i) ∨
      Center k (B.part i) (B.mask f i) (B.mask e i) (W i) (Z i)) :
    Pack (insert e (insert f H)) (univ.erase v) (p+1) := by
  have near : ∀ M, B.pool z M ⊆ (I z).erase z := by
    intro M i hi
    refine mem_erase.mpr ⟨?_,hI z M (mem_insert_of_mem hi)⟩
    intro h
    subst i
    exact B.oriented z z M M hi hi
  obtain ⟨hd,hr⟩ := B.clash_masks hparts hv hguard heSmall hfSmall ho hc
  exact B.clash hm hold he hf hve hvf hd hp hq hpq
    (union_subset (hP.trans (near _)) (hQ.trans (near _))) hI hg hr
