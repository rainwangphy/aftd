import AFTD.Prelude

/-!
# ulam_three_endpoint_obstruction

Topic: combinatorics   Node: cd8bb5ca3961

Provenance: original. Related work: IN-3880, OP-4544. Numerical projection route in ulam_three_shadow_pair. Related work arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2. See the campaign notes prefix.md and cyclic.md.

The following universal bound on three nonempty families of cyclic rank templates is false. For a positive integer m, templates are weakly increasing triples from 0 to m−1. Take finite sets A,B,C of such triples for special-letter orders 012,120,201 respectively. For each choice of one special letter project templates onto its rank, recording also the relative order of the other two letters. Suppose at most m outcomes occur. Also project onto the ordered pair of ranks of the other two, recording their relative order, and suppose at most m(m+1)/2 outcomes occur for each choice. It does not follow that the sum of the sizes of A,B,C is at most m(m+1)(m+2)/6.
-/

namespace UEnds
open Finset
abbrev T := ℕ × ℕ × ℕ
abbrev Rows := Finset T

def x (u : T) := u.1
def y (u : T) := u.2.1
def z (u : T) := u.2.2
def xy (u : T) := (x u,y u)
def yz (u : T) := (y u,z u)
def xz (u : T) := (x u,z u)

def Valid (m : ℕ) (A : Rows) :=
  ∀ u ∈ A, x u ≤ y u ∧ y u ≤ z u ∧ z u < m

def Budgets (m : ℕ) (A B C : Rows) :=
  (A.image x ∪ B.image z).card + (C.image y).card ≤ m ∧
  (B.image x ∪ C.image z).card + (A.image y).card ≤ m ∧
  (C.image x ∪ A.image z).card + (B.image y).card ≤ m ∧
  (A.image yz ∪ B.image xy).card + (C.image xz).card ≤ m*(m+1)/2 ∧
  (B.image yz ∪ C.image xy).card + (A.image xz).card ≤ m*(m+1)/2 ∧
  (C.image yz ∪ A.image xy).card + (B.image xz).card ≤ m*(m+1)/2

def A : Rows :=
  (Ico 4 30).biUnion fun v => (Ico (max 9 v) 34).biUnion fun w =>
    (range (min (v+1) (w-4))).image fun t => (t,v,w)
def B : Rows := range 7 ×ˢ (Ico 7 16 ×ˢ Ico 16 33)
def C : Rows := {(33,33,33)}

lemma a_bounds {u : T} (hu : u ∈ A) :
    4 ≤ y u ∧ y u < 30 ∧ 9 ≤ z u ∧ z u < 34 ∧
    x u ≤ y u ∧ y u ≤ z u ∧ x u + 5 ≤ z u := by
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp hu
  obtain ⟨w,hw,h⟩ := mem_biUnion.mp h
  obtain ⟨t,ht,rfl⟩ := mem_image.mp h
  simp only [mem_range,mem_Ico] at hv hw ht
  simp only [x,y,z]
  omega

lemma b_bounds {u : T} (hu : u ∈ B) :
    x u < 7 ∧ 7 ≤ y u ∧ y u < 16 ∧ 16 ≤ z u ∧ z u < 33 := by
  simpa only [B,mem_product,mem_Ico,mem_range,x,y,z,and_assoc] using hu

lemma ca : A.card = 6070 := by
  have inner (v : ℕ) :
      ((Ico (max 9 v) 34).biUnion fun w =>
        (range (min (v+1) (w-4))).image fun t => (t,v,w)).card =
        ∑ w ∈ Ico (max 9 v) 34, min (v+1) (w-4) := by
    rw [card_biUnion]
    · refine sum_congr rfl (fun w _ => ?_)
      rw [card_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h),card_range]
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨t,_,rfl⟩ := mem_image.mp hu
    obtain ⟨s,_,e⟩ := mem_image.mp hv
    exact ne (congrArg (fun t : T => t.2.2) e.symm)
  unfold A
  rw [card_biUnion]
  · refine (sum_congr rfl (fun v _ => inner v)).trans ?_
    decide +kernel
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨w,_,h⟩ := mem_biUnion.mp hu
  obtain ⟨v,_,g⟩ := mem_biUnion.mp hv
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  obtain ⟨s,_,e⟩ := mem_image.mp g
  exact ne (congrArg (fun t : T => t.2.1) e.symm)

lemma cb : B.card = 1071 := by
  simp [B,card_product,Nat.card_Ico]


def pairs (m s : ℕ) := (range m).biUnion fun j => (range (j+1-s)).image fun i => (i,j)

lemma pair_mem {i j m s : ℕ} (h : i+s ≤ j) (t : j < m) : (i,j) ∈ pairs m s :=
  mem_biUnion.mpr ⟨j,mem_range.mpr t,mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩⟩

lemma pair_card (m s : ℕ) : (pairs m s).card = ∑ j ∈ range m, (j+1-s) := by
  unfold pairs
  rw [card_biUnion]
  · refine sum_congr rfl (fun j _ => ?_)
    rw [card_image_of_injective _ (by intro i j h; exact congrArg Prod.fst h),card_range]
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro u hu hv
  obtain ⟨t,_,rfl⟩ := mem_image.mp hu
  obtain ⟨s,_,e⟩ := mem_image.mp hv
  exact ne (congrArg Prod.snd e.symm)

lemma covered {α : Type} [DecidableEq α] {X Y : Rows} {f g : T → α} (D : Finset α)
    (h : ∀ u ∈ X, f u ∈ D) (k : ∀ u ∈ Y, g u ∈ D) :
    (X.image f ∪ Y.image g).card ≤ D.card := by
  apply card_le_card
  exact union_subset (image_subset_iff.mpr h) (image_subset_iff.mpr k)

lemma budgets : Budgets 34 A B C := by
  have r0 : (A.image x ∪ B.image z).card ≤ 33 := by
    rw [← card_range 33]
    apply covered
    · intro u hu
      have := a_bounds hu
      exact mem_range.mpr (by omega)
    intro u hu
    exact mem_range.mpr (b_bounds hu).2.2.2.2
  have r1 : (A.image y).card ≤ 26 := by
    have sub : A.image y ⊆ Ico 4 30 := image_subset_iff.mpr (fun u hu =>
      mem_Ico.mpr ⟨(a_bounds hu).1,(a_bounds hu).2.1⟩)
    simpa [Nat.card_Ico] using card_le_card sub
  have r2 : (C.image x ∪ A.image z).card ≤ 25 := by
    have d : (Ico 9 34).card = 25 := by simp [Nat.card_Ico]
    rw [← d]
    apply covered
    · simp [C,x]
    intro u hu
    exact mem_Ico.mpr ⟨(a_bounds hu).2.2.1,(a_bounds hu).2.2.2.1⟩
  have bx : B.image x ⊆ range 7 :=
    image_subset_iff.mpr (fun u hu => mem_range.mpr (b_bounds hu).1)
  have by' : B.image y ⊆ Ico 7 16 := image_subset_iff.mpr (fun u hu =>
    mem_Ico.mpr ⟨(b_bounds hu).2.1,(b_bounds hu).2.2.1⟩)
  have bz : B.image z ⊆ Ico 16 33 := image_subset_iff.mpr (fun u hu =>
    mem_Ico.mpr (b_bounds hu).2.2.2)
  have bi : (B.image x ∪ C.image z).card ≤ 8 := by
    have h := (card_union_le (B.image x) (C.image z)).trans
      (Nat.add_le_add (card_le_card bx) card_image_le)
    simpa [C] using h
  have bj : (B.image y).card ≤ 9 := by simpa [Nat.card_Ico] using card_le_card by'
  have p : (A.image yz ∪ B.image xy).card ≤ 594 := by
    let D := (pairs 34 0).erase (33,33)
    have d : D.card = 594 := by
      unfold D
      rw [card_erase_of_mem (pair_mem (by decide) (by decide)),pair_card]
      decide +kernel
    rw [← d]
    apply covered
    · intro u hu
      have := a_bounds hu
      apply mem_erase.mpr
      exact ⟨fun e => (by have eq : y u = 33 := congrArg Prod.fst e; omega),
        pair_mem (by omega) (by omega)⟩
    intro u hu
    have := b_bounds hu
    exact mem_erase.mpr ⟨fun e => (by have eq : x u = 33 := congrArg Prod.fst e; omega),
      pair_mem (by omega) (by omega)⟩


  have q : (A.image xz).card ≤ 435 := by
    have sub : A.image xz ⊆ pairs 34 5 := by
      apply image_subset_iff.mpr
      intro u hu
      have := a_bounds hu
      exact pair_mem (by omega) (by omega)
    refine (card_le_card sub).trans ?_
    rw [pair_card]
    decide +kernel
  have r : (A.image xy).card ≤ 465 := by
    have sub : A.image xy ⊆ pairs 30 0 := by
      apply image_subset_iff.mpr
      intro u hu
      have := a_bounds hu
      exact pair_mem (by omega) (by omega)
    refine (card_le_card sub).trans ?_
    rw [pair_card]
    decide +kernel
  have s : (B.image yz).card ≤ 153 := by
    have sub : B.image yz ⊆ Ico 7 16 ×ˢ Ico 16 33 :=
      image_subset_iff.mpr (fun u hu => mem_product.mpr
        ⟨by' (mem_image_of_mem _ hu),bz (mem_image_of_mem _ hu)⟩)
    simpa [Nat.card_Ico] using card_le_card sub
  have t : (B.image xz).card ≤ 119 := by
    have sub : B.image xz ⊆ range 7 ×ˢ Ico 16 33 :=
      image_subset_iff.mpr (fun u hu => mem_product.mpr
        ⟨bx (mem_image_of_mem _ hu),bz (mem_image_of_mem _ hu)⟩)
    simpa [Nat.card_Ico] using card_le_card sub
  have c (f : T → ℕ × ℕ) : (C.image f).card = 1 := by simp [C]
  have d : (C.image y).card = 1 := by simp [C]
  have e := card_union_le (B.image yz) (C.image xy)
  have f := card_union_le (C.image yz) (A.image xy)
  rw [c] at e f
  unfold Budgets
  rw [c]
  omega

end UEnds

open UEnds

theorem ulam_three_endpoint_obstruction :
    ¬∀ (m : ℕ) (A B C : UEnds.Rows), 1 ≤ m →
      UEnds.Valid m A → UEnds.Valid m B → UEnds.Valid m C →
      A.Nonempty → B.Nonempty → C.Nonempty → UEnds.Budgets m A B C →
      A.card + B.card + C.card ≤ m*(m+1)*(m+2)/6 := by
    have va : Valid 34 A := by
      intro u hu
      have := a_bounds hu
      omega
    have vb : Valid 34 B := by
      intro u hu
      have := b_bounds hu
      omega
    have vc : Valid 34 C := by simp [Valid,C,x,y,z]
    intro h
    have ha := Finset.card_pos.mp (show 0 < A.card by rw [ca]; decide)
    have hb := Finset.card_pos.mp (show 0 < B.card by rw [cb]; decide)
    have bad := h 34 A B C (by decide) va vb vc ha hb (by simp [C]) budgets
    rw [ca,cb] at bad
    simp [C] at bad
