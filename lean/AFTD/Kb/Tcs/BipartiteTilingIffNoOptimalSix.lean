import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePartitionFourOrSix
import AFTD.Kb.Tcs.BipartiteBalancedBlockUniqueExit

/-!
# bipartite_tiling_iff_no_optimal_six

Topic: graphs   Node: df449ec7568e

Provenance: helper lemma. Lean bridge from the optimal partition alternative to the exact partner-map formulation of OP-3897, arXiv:2612.27174 section 6. A true cell directs an arc from a row to a column and a false cell reverses it.

Let A be a Boolean matrix with half of each row and column true. There are commuting row and column partner involutions at each cell, each preserving the other partner index and reversing the bit, if and only if no partition of its arcs into the maximum number of nonempty balanced blocks contains a block with six arcs. True cells direct arcs from rows to columns, false cells from columns to rows. Each balanced block has equal incoming and outgoing counts at each vertex.
-/

namespace SixMatrix
open Finset SixReduction
variable {m n : ℕ} (A : Fin m → Fin n → Bool)
abbrev Cell (m n : ℕ) := Fin m × Fin n
abbrev Vertex (m n : ℕ) := Fin m ⊕ Fin n

def src (e : Cell m n) : Vertex m n :=
  if A e.1 e.2 then .inl e.1 else .inr e.2
def dst (e : Cell m n) : Vertex m n :=
  if A e.1 e.2 then .inr e.2 else .inl e.1
def side : Vertex m n → Bool := Sum.elim (fun _ => true) (fun _ => false)
def tile (i : Fin m) (j : Fin n) (k : Fin m) (l : Fin n) : Finset (Cell m n) :=
  {(i,j),(k,j),(i,l),(k,l)}

lemma board : Board (src A) (dst A) side := by
  constructor
  · rintro ⟨i,j⟩
    cases h : A i j <;> simp [src,dst,h,side]
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases h : A i j <;> cases f : A k l <;> simp [src,dst,h,f] <;> grind
  · rintro ⟨i,j⟩ ⟨k,l⟩
    cases h : A i j <;> cases f : A k l <;> simp [src,dst,h,f] <;> grind
  · rintro (i|j) (k|l) h
    · simp [side] at h
    · exact ⟨(i,l),by cases e : A i l <;> simp [src,dst,e]⟩
    · exact ⟨(k,j),by cases e : A k j <;> simp [src,dst,e]⟩
    · simp [side] at h

lemma total
    (hr : ∀ i, 2 * (univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (univ.filter (fun i => A i j = true)).card = m) :
    Balanced (src A) (dst A) univ := by
  rintro (i|j)
  · have step (k : Fin m) (l : Fin n) :
        (if src A (k,l) = Sum.inl i then (1 : ℤ) else 0) -
        (if dst A (k,l) = Sum.inl i then (1 : ℤ) else 0) =
        if k = i then 2 * (if A i l then (1 : ℤ) else 0) - 1 else 0 := by
      by_cases e : k = i
      · subst k
        cases h : A i l <;> simp [src,dst,h]
      · cases h : A k l <;> simp [src,dst,h,e]
    unfold flow
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [step,sum_ite_eq',mem_univ,if_true]
    rw [sum_sub_distrib,← mul_sum,← sum_filter]
    simp
    <;> have := hr i
    <;> omega
  · have step (k : Fin m) (l : Fin n) :
        (if src A (k,l) = Sum.inr j then (1 : ℤ) else 0) -
        (if dst A (k,l) = Sum.inr j then (1 : ℤ) else 0) =
        if l = j then 1 - 2 * (if A k j then (1 : ℤ) else 0) else 0 := by
      by_cases e : l = j
      · subst l
        cases h : A k j <;> simp [src,dst,h]
      · cases h : A k l <;> simp [src,dst,h,e]
    unfold flow
    rw [Fintype.sum_prod_type]
    simp only [step,sum_ite_eq',mem_univ,if_true]
    rw [sum_sub_distrib,← mul_sum,← sum_filter]
    simp
    <;> have := hc j
    <;> omega

variable {B : Finset (Cell m n)} {i k : Fin m} {j l : Fin n}

lemma rowOther (h : Balanced (src A) (dst A) B) (e : (i,j) ∈ B) :
    ∃ l, (i,l) ∈ B ∧ A i l ≠ A i j := by
  cases p : A i j
  · obtain ⟨⟨x,y⟩,mem,eq⟩ := h.next e
    cases f : A x y <;> simp [src,dst,p,f] at eq
    subst x
    exact ⟨y,mem,by simp [f]⟩
  · obtain ⟨⟨x,y⟩,mem,eq⟩ := h.rev.next e
    cases f : A x y <;> simp [src,dst,p,f] at eq
    subst x
    exact ⟨y,mem,by simp [f]⟩

lemma colOther (h : Balanced (src A) (dst A) B) (e : (i,j) ∈ B) :
    ∃ k, (k,j) ∈ B ∧ A k j ≠ A i j := by
  cases p : A i j
  · obtain ⟨⟨x,y⟩,mem,eq⟩ := h.rev.next e
    cases f : A x y <;> simp [src,dst,p,f] at eq
    subst y
    exact ⟨x,mem,by simp [f]⟩
  · obtain ⟨⟨x,y⟩,mem,eq⟩ := h.next e
    cases f : A x y <;> simp [src,dst,p,f] at eq
    subst y
    exact ⟨x,mem,by simp [f]⟩

lemma corners (h : Balanced (src A) (dst A) B) (four : B.card = 4) (e : (i,j) ∈ B) :
    ∃ k l, B = tile i j k l ∧ A k j ≠ A i j ∧ A i l ≠ A i j ∧ A k l = A i j := by
  obtain ⟨k,ki,kk⟩ := colOther A h e
  obtain ⟨l,li,ll⟩ := rowOther A h e
  obtain ⟨p,hp,kp⟩ := rowOther A h ki
  obtain ⟨q,hq,lq⟩ := colOther A h li
  have ik : i ≠ k := by grind
  have jl : j ≠ l := by grind
  have jp : j ≠ p := by grind
  have qi : q ≠ i := by grind
  have sub : ({(i,j),(k,j),(i,l),(k,p)} : Finset (Cell m n)) ⊆ B := by
    simp [insert_subset_iff,e,ki,li,hp]
  have eq := eq_of_subset_of_card_le sub (by simp [four,ik,jl,jp,Ne.symm ik])
  rw [← eq] at hq
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hq
  have pl : p = l := by grind
  subst p
  exact ⟨k,l,eq.symm,kk,ll,by rw [Bool.eq_not_iff.mpr kp,Bool.eq_not_iff.mpr kk]; simp⟩

lemma block_unique {P : Multiset (Finset (Cell m n))} (h : Part (src A) (dst A) P)
    {X Y : Finset (Cell m n)} (hx : X ∈ P) (hy : Y ∈ P)
    {a : Cell m n} (ax : a ∈ X) (ay : a ∈ Y) : X = Y := by
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hx
  rcases Multiset.mem_cons.mp hy with eq|hr
  · exact eq.symm
  · obtain ⟨Q,rfl⟩ := Multiset.exists_cons_of_mem hr
    exact (disjoint_left.mp (separated h) ax ay).elim

def Tiling : Prop :=
  ∃ (r : Fin m → Fin n → Fin m) (c : Fin m → Fin n → Fin n), ∀ i j,
    r (r i j) j = i ∧ c i (c i j) = j ∧
    r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
    A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j

lemma from_fours {P : Multiset (Finset (Cell m n))} (part : Part (src A) (dst A) P)
    (size : ∀ B ∈ P, B.card = 4) : Tiling A := by
  have select : ∀ i j, ∃ B ∈ P, (i,j) ∈ B := fun i j =>
    occ_pos.mp (by rw [part.1]; decide)
  choose B member contains using select
  have sel (i j) := corners A (part.2 _ (member i j)).2 (size _ (member i j)) (contains i j)
  choose r c shape ri cj same using sel
  have row (i j) : r i j ≠ i := fun h => ri i j (by rw [h])
  have col (i j) : c i j ≠ j := fun h => cj i j (by rw [h])
  have closed (i j k l) (mem : (k,l) ∈ B i j) : B k l = B i j :=
    block_unique A part (member k l) (member i j) (contains _ _) mem
  have rc (i j) : B (r i j) j = B i j := closed _ _ _ _ (by rw [shape]; simp [tile])
  have cc (i j) : B i (c i j) = B i j := closed _ _ _ _ (by rw [shape]; simp [tile])
  have restrict (i j k l) (he : B k l = B i j) :
      (r k l = i ∨ r k l = r i j) ∧ (c k l = j ∨ c k l = c i j) := by
    have hm : (r k l,c k l) ∈ B k l := by rw [shape]; simp [tile]
    rw [he,shape] at hm
    simp only [tile,mem_insert,mem_singleton,Prod.mk.injEq] at hm
    tauto
  refine ⟨r,c,fun i j => ?_⟩
  obtain ⟨u,v⟩ := restrict _ _ _ _ (rc i j)
  obtain ⟨w,z⟩ := restrict _ _ _ _ (cc i j)
  exact ⟨u.resolve_right (row _ _),z.resolve_right (col _ _),
    w.resolve_left (row _ _),v.resolve_left (col _ _),ri _ _,cj _ _⟩

lemma tile_bal (ki : A k j ≠ A i j) (lj : A i l ≠ A i j) (kl : A k l = A i j) :
    Balanced (src A) (dst A) (tile i j k l) := by
  have ik : i ≠ k := by grind
  have jl : j ≠ l := by grind
  intro v
  unfold flow tile
  rw [sum_insert (by simp [ik,jl] : (i,j) ∉ ({(k,j),(i,l),(k,l)} : Finset (Cell m n))),
      sum_insert (by simp [ik.symm,jl] : (k,j) ∉ ({(i,l),(k,l)} : Finset (Cell m n))),
      sum_insert (by simp [ik] : (i,l) ∉ ({(k,l)} : Finset (Cell m n))),sum_singleton]
  cases hj : A i j
  · have x : A k j = true := by grind
    have y : A i l = true := by grind
    simp only [src,dst,kl,hj,x,y,if_true,Bool.false_eq_true,if_false]
    ring
  · have x : A k j = false := by grind
    have y : A i l = false := by grind
    simp only [src,dst,kl,hj,x,y,if_true,Bool.false_eq_true,if_false]
    ring

lemma to_fours (h : Tiling A) :
    ∃ P, Part (src A) (dst A) P ∧ ∀ B ∈ P, B.card = 4 := by
  obtain ⟨r,c,H⟩ := h
  let L (z : Cell m n) := tile z.1 z.2 (r z.1 z.2) (c z.1 z.2)
  have self (z : Cell m n) : z ∈ L z := by rcases z with ⟨i,j⟩; simp [L,tile]
  have vr (i j) : L (r i j,j) = L (i,j) := by
    obtain ⟨u,_,_,v,_⟩ := H i j
    ext
    simp only [L,tile,u,v,mem_insert,mem_singleton]
    tauto
  have vc (i j) : L (i,c i j) = L (i,j) := by
    obtain ⟨_,u,v,_⟩ := H i j
    ext
    simp only [L,tile,u,v,mem_insert,mem_singleton]
    tauto
  have keep (x y : Cell m n) (mem : x ∈ L y) : L x = L y := by
    rcases y with ⟨i,j⟩
    simp only [L,tile,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · rfl
    · exact vr i j
    · exact vc i j
    · have z := vr i (c i j)
      rw [(H i j).2.2.1] at z
      exact z.trans (vc i j)
  let S := univ.image L
  have good (D) (hd : D ∈ S) : (D.Nonempty ∧ Balanced (src A) (dst A) D) ∧ D.card = 4 := by
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hd
    obtain ⟨_,_,_,w,ki,lj⟩ := H i j
    have kl : A (r i j) (c i j) = A i j := by
      have p := (H (r i j) j).2.2.2.2.2
      rw [w] at p
      cases f : A i j <;> cases g : A (r i j) j <;> cases e : A (r i j) (c i j) <;> grind
    have ik : i ≠ r i j := by grind
    have jl : j ≠ c i j := by grind
    exact ⟨⟨⟨(i,j),self _⟩,tile_bal A ki lj kl⟩,by simp [L,tile,ik,ik.symm,jl]⟩
  refine ⟨S.val,⟨?_,fun D hd => (good D hd).1⟩,fun D hd => (good D hd).2⟩
  intro x
  change (∑ D ∈ S, if x ∈ D then (1 : ℕ) else 0) = 1
  rw [sum_eq_single_of_mem (L x) (mem_image.mpr ⟨x,mem_univ _,rfl⟩)]
  · exact if_pos (self _)
  · intro D hd ne
    apply if_neg
    intro mem
    obtain ⟨y,_,rfl⟩ := mem_image.mp hd
    exact ne (keep x y mem).symm

lemma count (P : Multiset (Finset (Cell m n))) :
    ∑ x, occ P x = (P.map Finset.card).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [occ]
  | cons T Q ih =>
    simp only [occ_cons,sum_add_distrib,ih,Multiset.map_cons,Multiset.sum_cons]
    rw [← sum_filter]
    simp

lemma defect (P : Multiset (Finset (Cell m n))) (lo : ∀ B ∈ P, 4 ≤ B.card) :
    4 * P.card ≤ (P.map Finset.card).sum ∧
    (4 * P.card = (P.map Finset.card).sum ↔ ∀ B ∈ P, B.card = 4) := by
  induction P using Multiset.induction_on with
  | empty => simp
  | cons X Q ih =>
    obtain ⟨le,eq⟩ := ih fun B h => lo B (Multiset.mem_cons_of_mem h)
    have x := lo X (by simp)
    simp only [Multiset.card_cons,Multiset.map_cons,Multiset.sum_cons]
    refine ⟨by omega,?_,?_⟩
    · intro h B hB
      rcases Multiset.mem_cons.mp hB with rfl|hr
      · omega
      · exact eq.mp (by omega) B hr
    · intro h
      have z := eq.mpr fun B hB => h B (Multiset.mem_cons_of_mem hB)
      have y := h X (by simp)
      omega

end SixMatrix

open SixMatrix SixReduction in
theorem bipartite_tiling_iff_no_optimal_six (m n : ℕ) (A : Fin m → Fin n → Bool)
    (hr : ∀ i, 2 * (Finset.univ.filter (fun j => A i j = true)).card = n)
    (hc : ∀ j, 2 * (Finset.univ.filter (fun i => A i j = true)).card = m) :
    (∃ (r : Fin m → Fin n → Fin m) (c : Fin m → Fin n → Fin n), ∀ i j,
      r (r i j) j = i ∧ c i (c i j) = j ∧
      r i (c i j) = r i j ∧ c (r i j) j = c i j ∧
      A (r i j) j ≠ A i j ∧ A i (c i j) ≠ A i j) ↔
    ∀ P, Part (src A) (dst A) P →
      (∀ Q, Part (src A) (dst A) Q → Q.card ≤ P.card) →
        ∀ B ∈ P, B.card ≠ 6 := by
  constructor
  · intro til P part mx B hB
    obtain ⟨Q,good,fours⟩ := to_fours A til
    have low : ∀ C ∈ P, 4 ≤ C.card := fun C hC =>
      lower (board A) (part.2 C hC).1 (part.2 C hC).2
    have all := defect Q (fun C hC => le_of_eq (fours C hC).symm)
    have qq := all.2.mpr fours
    have eq : (P.map Finset.card).sum = (Q.map Finset.card).sum := by
      rw [← SixMatrix.count,← SixMatrix.count]
      exact Finset.sum_congr rfl fun x _ => (part.1 x).trans (good.1 x).symm
    obtain ⟨le,e⟩ := defect P low
    have mQ := mx Q good
    have four := e.mp (by omega) B hB
    omega
  · intro no
    obtain ⟨P,hP,mx,w⟩ := bipartite_partition_four_or_six _ _ _ (board A) (total A hr hc)
    rcases w with all|⟨B,hB,h6⟩
    · exact from_fours A hP all
    · exact (no P hP mx B hB h6).elim
