import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteTranslateTwoLeaves

/-!
# finite_marked_two_leaves

Topic: graphs   Node: 11fceed10b0f

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1 and the regular action in Section 3. Auxiliary to the short row construction over nonprime fields.

In a connected p-uniform hypertree with p≥3, let any covering subfamily be marked. For each admissible size at least three one can grow a subtree ending in two marked leaves, both attached to the earlier part.
-/

namespace WGTree
open Finset
variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    {E : I → Finset V} {p : ℕ}

lemma remaining (he : ∀ i, (E i).card=p) (hp : 3 ≤ p)
    (hc : Fintype.card I*(p-1)+1=Fintype.card V)
    (tr : ∀ P : V → Prop, (∀ i, ∀ x ∈ E i, ∀ y ∈ E i, P x → P y) →
      ∀ x y, P x → P y)
    {n : ℕ} {S : Finset V} (g : Grow E n S) :
    ∃ B : Finset I, Covers E B S ∧ S.card+B.card*(p-1)=Fintype.card V ∧
      ∀ i ∉ B, E i ⊆ S := by
  classical
  induction g with
  | root x =>
    refine ⟨univ,?_,by rw [card_univ,card_singleton]; omega,by simp⟩
    intro P h hv y
    exact tr P (fun i => h i (mem_univ _)) x y (hv _ (mem_singleton_self _))
  | @extend n S g i x hi ih =>
    obtain ⟨B,cov,size,used⟩ := ih
    have mem : i ∈ B := by
      by_contra no
      rw [inter_eq_left.mpr (used _ no)] at hi
      have := he i
      rw [hi,card_singleton] at this
      omega
    refine ⟨B.erase i,shrink cov i,?_,?_⟩
    · have e := card_union_add_card_inter (E i) S
      rw [hi,he,card_singleton,union_comm] at e
      rw [← card_erase_add_one mem,Nat.succ_mul] at size
      omega
    · intro j notmem
      by_cases h : j=i
      · subst j
        exact subset_union_right
      exact Subset.trans (used j (fun he => notmem (mem_erase.mpr ⟨h,he⟩))) subset_union_left

omit [Fintype I] in
lemma single_touch [DecidableEq I] (he : ∀ i, (E i).card=p)
    {S : Finset V} {B : Finset I} (cov : Covers E B S)
    (size : S.card+B.card*(p-1)=Fintype.card V)
    {i : I} (mem : i ∈ B) {x : V} (hx : x ∈ E i) (hs : x ∈ S) :
    E i ∩ S = {x} := by
  have h := bound he (shrink cov i)
  have c := card_union_add_card_inter (E i) S
  rw [he,union_comm] at c
  rw [← card_erase_add_one mem,Nat.succ_mul] at size
  have sub : ({x} : Finset V) ⊆ E i ∩ S :=
    singleton_subset_iff.mpr (mem_inter.mpr ⟨hx,hs⟩)
  exact (eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm

lemma replace_leaf (he : ∀ i, (E i).card=p) (hp : 3 ≤ p)
    (hc : Fintype.card I*(p-1)+1=Fintype.card V)
    (tr : ∀ P : V → Prop, (∀ i, ∀ x ∈ E i, ∀ y ∈ E i, P x → P y) →
      ∀ x y, P x → P y)
    (M : I → Prop) (all : ∀ x, ∃ j, M j ∧ x ∈ E j)
    {m : ℕ} {S : Finset V} (g : Grow E (m+1) S) {i : I} {x : V}
    (hi : E i ∩ S={x}) (bad : ¬M i) :
    ∃ T j k y z, Grow E (m+1) T ∧ E j ∩ T={y} ∧ E k ∩ (T ∪ E j)={z} ∧ z ∈ T ∧ M j ∧ M k := by
  classical
  have hx := mem_inter.mp (show x ∈ E i ∩ S by simp [hi])
  obtain ⟨U,_,_,gu,xu,_,hu⟩ := prune g x hx.2
  have sub : U ⊆ S := by rw [← hu]; exact subset_union_left
  have touch : E i ∩ U={x} := by
    exact Subset.antisymm ((inter_subset_inter (Subset.refl _) sub).trans (le_of_eq hi))
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hx.1,xu⟩))
  obtain ⟨B,cov,size,used⟩ := remaining he hp hc tr gu
  have fresh (y) (hy : y ∈ (E i).erase x) : y ∉ U := by
    obtain ⟨ne,hm⟩ := mem_erase.mp hy
    intro h
    have t := mem_inter.mpr ⟨hm,h⟩
    rw [touch,mem_singleton] at t
    exact ne t
  have plenty : 1 < ((E i).erase x).card := by rw [card_erase_of_mem hx.1,he]; omega
  obtain ⟨y,hy,z,hz,ny⟩ := one_lt_card.mp plenty
  have yi := (mem_erase.mp hy).2
  have zi := (mem_erase.mp hz).2
  have im : i ∈ B := by_contra fun no => fresh y hy (used _ no yi)
  let T := U ∪ E i
  have sz : T.card+(B.erase i).card*(p-1)=Fintype.card V := by
    have c := card_union_add_card_inter (E i) U
    rw [touch,he,card_singleton,union_comm] at c
    rw [← card_erase_add_one im,Nat.succ_mul] at size
    unfold T
    omega
  obtain ⟨j,mj,yj⟩ := all y
  obtain ⟨k,mk,zk⟩ := all z
  have jm : j ∈ B.erase i :=
    mem_erase.mpr ⟨fun e => bad (e ▸ mj),by_contra fun no => fresh _ hy (used _ no yj)⟩
  have km : k ∈ B.erase i :=
    mem_erase.mpr ⟨fun e => bad (e ▸ mk),by_contra fun no => fresh _ hz (used _ no zk)⟩
  have hj := single_touch he (shrink cov i) sz jm yj (mem_union_right _ yi)
  have zt : z ∈ T := mem_union_right _ zi
  have ne : k ≠ j := by
    intro eq
    subst k
    have h : z ∈ E j ∩ (U ∪ E i) := mem_inter.mpr ⟨zk,zt⟩
    rw [hj,mem_singleton] at h
    exact ny h.symm
  have sz' : (T ∪ E j).card+((B.erase i).erase j).card*(p-1)=Fintype.card V := by
    have c := card_union_add_card_inter (E j) (U ∪ E i)
    rw [hj,he,card_singleton,union_comm] at c
    rw [← card_erase_add_one jm,Nat.succ_mul] at sz
    unfold T at *
    omega
  exact ⟨T,j,k,y,z,.extend gu i x touch,hj,
    single_touch he (shrink (shrink cov i) j) sz' (mem_erase.mpr ⟨ne,km⟩)
      zk (mem_union_left _ zt),zt,mj,mk⟩

end WGTree

open WGTree Finset in
theorem finite_marked_two_leaves {V I : Type*} [Fintype V] [Fintype I] [Nonempty V] [DecidableEq V]
    (E : I → Finset V) (p : ℕ) (hp : 3 ≤ p)
    (he : ∀ i, (E i).card=p) (hc : Fintype.card I*(p-1)+1=Fintype.card V)
    (tr : ∀ P : V → Prop, (∀ i, ∀ x ∈ E i, ∀ y ∈ E i, P x → P y) →
      ∀ x y, P x → P y)
    (M : I → Prop) (all : ∀ x, ∃ j, M j ∧ x ∈ E j)
    (m : ℕ) (hm : m+3 ≤ Fintype.card I) :
    ∃ T j k y z, Grow E (m+1) T ∧ E j ∩ T={y} ∧ E k ∩ (T ∪ E j)={z} ∧ z ∈ T ∧ M j ∧ M k := by
  obtain ⟨T,j,k,y,z,g,hj,hk,hz⟩ := finite_translate_two_leaves E univ p (by omega)
    he (by rwa [card_univ]) (fun P h => tr P (fun i => h i (mem_univ _))) (m+1)
    (by rwa [card_univ])
  by_cases mj : M j
  · by_cases mk : M k
    · exact ⟨T,j,k,y,z,g,hj,hk,hz,mj,mk⟩
    have zk := (mem_inter.mp (show z ∈ E k ∩ (T ∪ E j) by simp [hk])).1
    have h : E k ∩ T={z} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_inter.mpr ⟨zk,hz⟩))
      rw [← hk]
      exact inter_subset_inter (Subset.refl _) subset_union_left
    exact replace_leaf he hp hc tr M all g h mk
  exact replace_leaf he hp hc tr M all g hj mj
