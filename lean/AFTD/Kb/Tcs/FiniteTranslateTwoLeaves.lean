import AFTD.Prelude

/-!
# finite_translate_two_leaves

Topic: graphs   Node: c5d3115f0c94

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Construction using translated moment curves and the matching in (7).

Suppose p ≥ 2, all members of an indexed family have p elements, and the subfamily on B connects a finite nonempty set V by propagation within members, with |B|(p−1)+1 = |V|. For m+2 ≤ |B| one can grow from a singleton by m one-vertex attachments in the family, then make two more attachments whose anchors both lie in the first tree and whose new vertices are disjoint.
-/

namespace WGTree
open Finset
variable {V I : Type*} [DecidableEq V] {E : I → Finset V}

inductive Grow (E : I → Finset V) : ℕ → Finset V → Prop
  | root (x : V) : Grow E 0 {x}
  | extend {n S} (g : Grow E n S) (i : I) (x : V) (h : E i ∩ S = {x}) :
      Grow E (n+1) (S ∪ E i)

theorem card {S n p} (g : Grow E n S) (he : ∀ i, (E i).card = p) :
    S.card = 1+n*(p-1) := by
  induction g with
  | root => simp
  | @extend n S g i x h ih =>
    have c := card_union_add_card_inter S (E i)
    rw [inter_comm,h,card_singleton,he,ih] at c
    have hp : 0 < p := by
      rw [← he i,card_pos]
      exact ⟨x,(mem_inter.mp (show x ∈ E i ∩ S by simp [h])).1⟩
    rw [Nat.succ_mul]
    omega

theorem prune {S n} (g : Grow E (n+1) S) (z : V) (hz : z ∈ S) :
    ∃ T i x, Grow E n T ∧ z ∈ T ∧ E i ∩ T = {x} ∧ T ∪ E i = S := by
  induction n generalizing S z with
  | zero =>
    cases g with
    | @extend _ T gt i x h =>
      cases gt with
      | root a =>
        have hx := mem_inter.mp (show x ∈ E i ∩ ({a} : Finset V) by simp [h])
        have ha : x = a := mem_singleton.mp hx.2
        have e : ({a} : Finset V) ⊆ E i := singleton_subset_iff.mpr (ha ▸ hx.1)
        rw [union_eq_right.mpr e] at hz ⊢
        exact ⟨{z},i,z,.root z,mem_singleton_self _,
          inter_eq_right.mpr (singleton_subset_iff.mpr hz),
          union_eq_right.mpr (singleton_subset_iff.mpr hz)⟩
  | succ n ih =>
    cases g with
    | @extend _ T gt i x h =>
      by_cases hzt : z ∈ T
      · exact ⟨T,i,x,gt,hzt,h,rfl⟩
      have hx := mem_inter.mp (show x ∈ E i ∩ T by simp [h])
      obtain ⟨U,j,y,gu,xu,hj,rfl⟩ := ih gt x hx.2
      have hi : E i ∩ U = {x} := by
        ext a
        constructor
        · intro ha
          rw [← h]
          exact mem_inter.mpr ⟨(mem_inter.mp ha).1,mem_union_left _ (mem_inter.mp ha).2⟩
        · intro ha
          rw [mem_singleton] at ha
          subst a
          exact mem_inter.mpr ⟨hx.1,xu⟩
      refine ⟨U ∪ E i,j,y,.extend gu i x hi,mem_union_right _ ((mem_union.mp hz).resolve_left hzt),?_,?_⟩
      · rw [← hj]
        ext a
        simp only [mem_inter,mem_union]
        constructor
        · rintro ⟨a1,a2|a2⟩
          · exact ⟨a1,a2⟩
          · have hm : a ∈ E i ∩ (U ∪ E j) := mem_inter.mpr ⟨a2,mem_union_right U a1⟩
            rw [h, mem_singleton] at hm
            exact ⟨a1,hm.symm ▸ xu⟩
        · rintro ⟨a1,a2⟩
          exact ⟨a1,Or.inl a2⟩
      · rw [union_right_comm]

def Covers (E : I → Finset V) (B : Finset I) (S : Finset V) : Prop :=
  ∀ P : V → Prop, (∀ i ∈ B, ∀ x ∈ E i, ∀ y ∈ E i, P x → P y) →
    (∀ x ∈ S, P x) → ∀ x, P x

variable [Fintype V] [DecidableEq I] {p : ℕ}
omit [DecidableEq I] in
theorem pick {S : Finset V} {B : Finset I} (hs : S ≠ univ) (h : Covers E B S) :
    ∃ i ∈ B, (E i ∩ S).Nonempty := by
  by_contra bad
  apply hs
  apply eq_univ_of_forall
  refine h (fun x => x ∈ S) ?_ (fun _ h => h)
  intro i hi x hx y _ hxs
  exact (bad ⟨i,hi,x,mem_inter.mpr ⟨hx,hxs⟩⟩).elim

omit [Fintype V] in
theorem shrink {S : Finset V} {B : Finset I} (h : Covers E B S) (i : I) :
    Covers E (B.erase i) (S ∪ E i) := by
  intro P hp hS
  apply h P _ (fun x hx => hS x (mem_union_left _ hx))
  intro j hj x hx y hy hpx
  by_cases ji : j = i
  · subst j
    exact hS y (mem_union_right _ hy)
  exact hp j (mem_erase.mpr ⟨ji,hj⟩) x hx y hy hpx

theorem bound (he : ∀ i, (E i).card = p) {B : Finset I} {S : Finset V} (h : Covers E B S) :
    Fintype.card V ≤ S.card + B.card*(p-1) := by
  classical
  induction B using Finset.strongInductionOn generalizing S with
  | _ B ih =>
    by_cases hs : S = univ
    · simp [hs]
    obtain ⟨i,hi,hi'⟩ := pick hs h
    have hc := ih _ (erase_ssubset hi) (shrink h i)
    have c := card_union_add_card_inter (E i) S
    rw [he,union_comm] at c
    have := card_pos.mpr hi'
    rw [← card_erase_add_one hi,Nat.succ_mul]
    omega

theorem grow (he : ∀ i, (E i).card = p) (hp : 2 ≤ p)
    {B : Finset I} {S : Finset V} (h : Covers E B S)
    (hc : Fintype.card V = S.card+B.card*(p-1))
    {n} (g : Grow E n S) (m : ℕ) (hm : m ≤ B.card) :
    ∃ T, Grow E (n+m) T := by
  classical
  induction m generalizing n B S with
  | zero => exact ⟨S,g⟩
  | succ m ih =>
    have hs : S ≠ univ := by
      intro e
      rw [e,card_univ] at hc
      have := Nat.mul_pos (show 0 < B.card by omega) (show 0 < p-1 by omega)
      omega
    obtain ⟨i,hi,hi'⟩ := pick hs h
    have h' := shrink h i
    have c := card_union_add_card_inter (E i) S
    rw [he,union_comm] at c
    have h1 := card_pos.mpr hi'
    have h2 := bound he h'
    rw [← card_erase_add_one hi,Nat.succ_mul] at hc
    have ce : (E i ∩ S).card = 1 := by omega
    obtain ⟨x,hx⟩ := card_eq_one.mp ce
    rw [show n+m.succ = n.succ+m by omega]
    exact ih h' (by omega) (.extend g i x hx) (by rw [card_erase_of_mem hi]; omega)
end WGTree

open Finset

theorem finite_translate_two_leaves {V I : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (E : I → Finset V) (B : Finset I) (p : ℕ) (hp : 2 ≤ p)
    (he : ∀ i, (E i).card = p) (hc : B.card*(p-1)+1 = Fintype.card V)
    (h : ∀ P : V → Prop, (∀ i ∈ B, ∀ x ∈ E i, ∀ y ∈ E i, P x → P y) →
      ∀ x y, P x → P y)
    (m : ℕ) (hm : m+2 ≤ B.card) :
    ∃ S i j x y, WGTree.Grow E m S ∧ E i ∩ S = {x} ∧ E j ∩ (S ∪ E i) = {y} ∧ y ∈ S := by
  classical
  let v : V := Classical.arbitrary V
  have cover : WGTree.Covers E B {v} := fun P hp hs y => h P hp v y (hs v (mem_singleton_self _))
  obtain ⟨T,g⟩ := WGTree.grow he hp cover (by rw [card_singleton]; omega) (.root v) _ hm
  rw [zero_add] at g
  cases g with
  | @extend _ U gu j y hj =>
    have hy := (mem_inter.mp (show y ∈ E j ∩ U by simp [hj])).2
    obtain ⟨S,i,x,gs,ys,hi,rfl⟩ := WGTree.prune gu y hy
    exact ⟨S,i,j,x,y,gs,hi,hj,ys⟩
