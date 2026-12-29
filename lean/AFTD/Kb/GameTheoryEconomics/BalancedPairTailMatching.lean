import AFTD.Prelude

/-!
# balanced_pair_tail_matching

Topic: fair_division   Node: bc62956f168c

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Matching third items in balanced_triple_pair_pool. Experiment 91228, campaign note pool.md.

Let T contain q+s elements and Z be a subset of size s+q−r, where r < q. For each of q rows i fix a high set Dᵢ contained in T meeting Z at most once, and a forbidden set Lᵢ of size at most s and at most s+1−r. Assume any matching of distinct rows to distinct high elements has size at most r. One can assign each row a distinct nonforbidden element of T so that in every row getting a high element at most one unused element is high in that row.
-/

open Finset
set_option maxHeartbeats 1600000
namespace Tail3369
variable {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]
  {s r : ℕ} {T Z : Finset α} {L D : ι → Finset α}

omit [Fintype ι] in
lemma select (A : Finset ι) (E : ι → Finset α)
    (h : ∀ B ⊆ A, B.card ≤ (B.biUnion E).card) :
    ∃ f : ↥A → α, Function.Injective f ∧ ∀ i : ↥A, f i ∈ E i := by
  apply (all_card_le_biUnion_card_iff_exists_injective (fun i : ↥A => E i)).mp
  intro B
  have sub : B.image Subtype.val ⊆ A := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact a.property
  have size := h _ sub
  rw [card_image_of_injective _ Subtype.val_injective] at size
  refine size.trans (card_le_card ?_)
  intro z hz
  obtain ⟨i,hi,hz⟩ := mem_biUnion.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_biUnion.mpr ⟨a,ha,hz⟩

lemma reserve (len : T.card = Fintype.card ι+s)
    (loss : ∀ i, (L i).card ≤ s) {A : Finset ι} {Y : Finset α}
    (sub : Y ⊆ T) (sz : Y.card = A.card)
    (ok : ∀ i ∈ A, Disjoint Y (L i)) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ T \ L i) ∧
      ∀ y ∈ Y, ∃ i, f i = y := by
  let e : ↥A ≃ ↥Y := equivOfCardEq sz.symm
  let E := fun i => (T \ Y) \ L i
  obtain ⟨g,hg,good⟩ := select (Aᶜ) E (by
    intro B hb
    by_cases emp : B.Nonempty
    · obtain ⟨i,hi⟩ := emp
      have le : E i ⊆ B.biUnion E := fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
      apply le_trans _ (card_le_card le)
      have bc := card_le_card hb
      rw [card_compl] at bc
      have lo := loss i
      have ct := card_sdiff_add_card_eq_card sub
      have c := card_le_card_sdiff_add_card (s := T \ Y) (t := L i)
      unfold E
      omega
    · simp [not_nonempty_iff_eq_empty.mp emp])
  let f : ι → α := fun i => if hi : i ∈ A then (e ⟨i,hi⟩).val
    else g ⟨i,mem_compl.mpr hi⟩
  have fy i : f i ∈ Y ↔ i ∈ A := by
    by_cases hi : i ∈ A
    · simp only [f,dif_pos hi]
      exact iff_of_true (e ⟨i,hi⟩).property hi
    · have hh := (mem_sdiff.mp (mem_sdiff.mp (good ⟨i,mem_compl.mpr hi⟩)).1).2
      simp [f,hi,hh]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j eq
    have iff' := (fy i).symm.trans ((show f i ∈ Y ↔ f j ∈ Y by rw [eq]).trans (fy j))
    by_cases hi : i ∈ A
    · have hj := iff'.mp hi
      simp only [f,dif_pos hi,dif_pos hj] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    · have hj := mt iff'.mpr hi
      simp only [f,dif_neg hi,dif_neg hj] at eq
      exact congrArg Subtype.val (hg eq)
  · intro i
    by_cases hi : i ∈ A
    · exact mem_sdiff.mpr ⟨sub ((fy i).mpr hi),disjoint_left.mp (ok i hi) ((fy i).mpr hi)⟩
    · have hh := mem_sdiff.mp (good ⟨i,mem_compl.mpr hi⟩)
      simp only [f,dif_neg hi]
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp hh.1).1,hh.2⟩
  · intro y hy
    obtain ⟨i,h⟩ := e.surjective ⟨y,hy⟩
    exact ⟨i.val,by simp [f,i.property,h]⟩

lemma unionFull {A : Finset ι}
    (big : r < A.card) (dc : ∀ i ∈ A, r ≤ (D i).card)
    (rank : ∀ B : Finset ι, ∀ g : ↥B → α, Function.Injective g →
      (∀ i : ↥B, g i ∈ D i) → B.card ≤ r) :
    (A.biUnion D).card = r := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have sub : ∀ i ∈ A, D i ⊆ A.biUnion D := fun i h _ m => mem_biUnion.mpr ⟨i,h,m⟩
  apply le_antisymm _ ((dc i hi).trans (card_le_card (sub i hi)))
  by_contra! gt
  obtain ⟨B,ba,sz⟩ := exists_subset_card_eq (show r+1 ≤ A.card from big)
  have check (C : Finset ι) (ca : C ⊆ A) (cs : C.card = r+1) :
      (C.biUnion D).card ≤ r := by
    by_contra! bad
    obtain ⟨g,hg,ok⟩ := select C D (by
      intro S sc
      by_cases eq : S = C
      · rw [eq]; omega
      have lt := card_lt_card (show S ⊂ C from ⟨sc,fun h => eq (Subset.antisymm sc h)⟩)
      by_cases pos : S.Nonempty
      · obtain ⟨j,hj⟩ := pos
        exact le_trans (show S.card ≤ r by omega) ((dc j (ca (sc hj))).trans
          (card_le_card (show D j ⊆ S.biUnion D from fun _ h => mem_biUnion.mpr ⟨j,hj,h⟩)))
      · simp [not_nonempty_iff_eq_empty.mp pos])
    have hm := rank C g hg ok
    omega
  obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card ((check B ba sz).trans_lt gt)
  obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
  have jb : j ∉ B := fun h => out (mem_biUnion.mpr ⟨j,h,xj⟩)
  obtain ⟨C,cb,cc⟩ := exists_subset_card_eq (show r ≤ B.card by omega)
  have small := check (insert j C) (insert_subset hj (cb.trans ba))
    (by rw [card_insert_of_notMem (fun h => jb (cb h)),cc])
  have large : r ≤ (C.biUnion D).card := by
    by_cases emp : C.Nonempty
    · obtain ⟨a,ha⟩ := emp
      exact (dc a (ba (cb ha))).trans (card_le_card (show D a ⊆ C.biUnion D from
        fun _ h => mem_biUnion.mpr ⟨a,ha,h⟩))
    · rw [not_nonempty_iff_eq_empty.mp emp,card_empty] at cc
      omega
  have xn : x ∉ C.biUnion D := by
    intro h
    obtain ⟨a,ha,hxa⟩ := mem_biUnion.mp h
    exact out (mem_biUnion.mpr ⟨a,cb ha,hxa⟩)
  rw [biUnion_insert] at small
  have inc : insert x (C.biUnion D) ⊆ D j ∪ C.biUnion D :=
    insert_subset (mem_union_left _ xj) subset_union_right
  have c := (card_le_card inc).trans small
  rw [card_insert_of_notMem xn] at c
  omega
end Tail3369

theorem balanced_pair_tail_matching {α ι : Type} [DecidableEq α] [DecidableEq ι] [Fintype ι]
    (r s : ℕ) (lt : r < Fintype.card ι) (T Z : Finset α)
    (len : T.card = Fintype.card ι + s) (sub : Z ⊆ T)
    (zlen : Z.card = s + (Fintype.card ι - r))
    (D L : ι → Finset α)
    (din : ∀ i, D i ⊆ T)
    (few : ∀ i, (D i ∩ Z).card ≤ 1)
    (loss : ∀ i, (L i).card ≤ s ∧ (L i).card + r ≤ s + 1)
    (rank : ∀ B : Finset ι, ∀ g : ↥B → α, Function.Injective g →
      (∀ i : ↥B, g i ∈ D i) → B.card ≤ r) :
    ∃ f : ι → α, Function.Injective f ∧ (∀ i, f i ∈ T \ L i) ∧
      ∀ i, f i ∈ D i → ∀ x ∈ D i, ∀ y ∈ D i,
        (∀ j, f j ≠ x) → (∀ j, f j ≠ y) → x = y := by
  classical
  let E := fun i => (T \ D i) \ L i
  by_cases good : ∀ A : Finset ι, A.card ≤ (A.biUnion E).card
  · obtain ⟨f,inj,h⟩ := (all_card_le_biUnion_card_iff_exists_injective E).mp good
    refine ⟨f,inj,fun i => ?_,fun i hi => ?_⟩
    · have m := mem_sdiff.mp (h i)
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp m.1).1,m.2⟩
    · exact ((mem_sdiff.mp (mem_sdiff.mp (h i)).1).2 hi).elim
  push Not at good
  obtain ⟨A,bad⟩ := good
  have an := card_le_univ A
  have need (i) (hi : i ∈ A) :
      r + Fintype.card ι ≤ (D i).card + A.card ∧
      ((D i).card + A.card ≤ r + Fintype.card ι → Disjoint (D i) (L i)) := by
    have ei : (E i).card < A.card := lt_of_le_of_lt (card_le_card
      (show E i ⊆ A.biUnion E from fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩)) bad
    unfold E at ei
    rw [card_sdiff,card_sdiff_of_subset (din i)] at ei
    have cap := (loss i).2
    have small := card_le_card (inter_subset_left (s₁ := L i) (s₂ := T \ D i))
    constructor
    · omega
    intro le
    have eq : L i = L i ∩ (T \ D i) := (eq_of_subset_of_card_le inter_subset_left (by omega)).symm
    apply disjoint_right.mpr
    intro x hx
    have m : x ∈ L i ∩ (T \ D i) := eq ▸ hx
    exact (mem_sdiff.mp (mem_inter.mp m).2).2
  have count : (T \ Z).card = r := by rw [card_sdiff_of_subset sub]; omega
  have small (i) : (D i).card ≤ r+1 := by
    have l := card_le_card (show D i \ Z ⊆ T \ Z from sdiff_subset_sdiff (din i) (Subset.refl Z))
    have c := card_sdiff_add_card_inter (D i) Z
    have d := few i
    omega
  by_cases big : r < A.card
  · let Y := A.biUnion D
    have inc : ∀ i ∈ A, D i ⊆ Y := fun i h _ m => mem_biUnion.mpr ⟨i,h,m⟩
    have yc : Y.card = r := Tail3369.unionFull big
      (fun i hi => by have := (need i hi).1; omega) rank
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have ia := card_le_card (inc i hi)
    have ni := (need i hi).1
    have all : A = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
    have same (j) : D j = Y := by
      have hj : j ∈ A := all.symm ▸ mem_univ _
      have := (need j hj).1
      exact eq_of_subset_of_card_le (inc j hj) (by omega)
    obtain ⟨B,ba,bc⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
    obtain ⟨f,inj,h,cover⟩ := Tail3369.reserve len (L := L) (fun i => (loss i).1)
      (A := B) (Y := Y) (biUnion_subset.mpr (fun j _ => din j)) (yc.trans bc.symm) (by
        intro j hj
        rw [← same j]
        exact (need j (ba hj)).2 (by rw [same j,yc]; omega))
    refine ⟨f,inj,h,?_⟩
    intro j _ x hx _ _ free _
    obtain ⟨a,ha⟩ := cover x (same j ▸ hx)
    exact (free a ha).elim
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
    have n := (need i hi).1
    have c := small i
    have ac : A.card = r := by omega
    have each (j) (hj : j ∈ A) : T \ Z ⊆ D j := by
      have ll := (need j hj).1
      have lc := card_sdiff_add_card_inter (D j) Z
      have l := few j
      have eq : D j \ Z = T \ Z :=
        eq_of_subset_of_card_le (sdiff_subset_sdiff (din j) (Subset.refl Z)) (by omega)
      rw [← eq]
      exact sdiff_subset
    obtain ⟨f,inj,h,cover⟩ := Tail3369.reserve len (L := L) (fun i => (loss i).1)
      (A := A) (Y := T \ Z) sdiff_subset (count.trans ac.symm) (by
        intro j hj
        have ls := small j
        exact ((need j hj).2 (by omega)).mono_left (each j hj))
    refine ⟨f,inj,h,?_⟩
    intro j _
    have inside (x) (hx : x ∈ D j) (free : ∀ a, f a ≠ x) : x ∈ D j ∩ Z := by
      refine mem_inter.mpr ⟨hx,?_⟩
      by_contra out
      obtain ⟨a,ha⟩ := cover x (mem_sdiff.mpr ⟨din j hx,out⟩)
      exact free a ha
    intro x hx y hy fx fy
    exact Finset.card_le_one.mp (few j) x (inside x hx fx) y (inside y hy fy)
