import AFTD.Prelude

/-!
# balanced_full_spare_obstruction

Topic: fair_division   Node: 521184c06a32

Provenance: helper lemma. IN-3290, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7 and Appendix B. See the campaign note proposals.md and experiment 89771. Obstruction even after dropping all degree bounds from the attempt to extend balanced_triangle_proposals. Experiments 89892, 89896 and 89900.

Take k ≥ 3, n ≥ 2k+1 and m = (k+1)n with n+1 marked points. Give each k-set score two if it avoids the marks, one if entirely marked, zero otherwise. Partition into n sets of size k+1 and retain k points in each. Suppose for each ordered pair i,j some k-subset of part j scores at most the retained set in part i. One part has exactly two marks and every other part has one. The exceptional part retains a set of score zero. There are k+1 unretained points every k-subset of which strictly beats that retained set.
-/

open Finset
set_option maxHeartbeats 1600000
namespace Pool3290
variable {n m k : ℕ} {M : Finset (Fin m)}
  {P C : Fin n → Finset (Fin m)}

noncomputable def value (M S : Finset (Fin m)) : ℝ := by
  classical
  exact if Disjoint S M then 2 else if S ⊆ M then 1 else 0

def fair (k : ℕ) (M : Finset (Fin m)) (P C : Fin n → Finset (Fin m)) :=
  ∀ i j, ∃ Y ⊆ P j, Y.card = k ∧ value M Y ≤ value M (C i)

lemma profile (hm : M.card = n+1) (p : ∀ i, (P i).card = k+1)
    (sep : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (cover : ∀ x, ∃ i, x ∈ P i)
    (sub : ∀ i, C i ⊆ P i) (c : ∀ i, (C i).card = k)
    (ef : fair k M P C) :
    ∃ i, (P i ∩ M).card = 2 ∧ (∀ j, j ≠ i → (P j ∩ M).card = 1) ∧
      0 < (C i ∩ M).card := by
  classical
  let a := fun i => (P i ∩ M).card
  have total : ∑ i, a i = n+1 := by
    have eq : univ.biUnion (fun i => P i ∩ M) = M := by
      ext x
      obtain ⟨j,hj⟩ := cover x
      exact ⟨fun hx => by
        obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
        exact (mem_inter.mp h).2,
        fun h => mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨hj,h⟩⟩⟩
    rw [← hm,← eq] 
    rw [card_biUnion (fun i _ j _ ne => (sep i j ne).mono inter_subset_left inter_subset_left)]
  have someTwo : ∃ i, 2 ≤ a i := by
    by_contra! no
    have e : ∑ i, a i ≤ ∑ _i : Fin n, 1 := sum_le_sum (fun i _ => by have := no i; omega)
    simp only [total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at e
    omega
  obtain ⟨i,hi⟩ := someTwo
  have core : 0 < (C i ∩ M).card := by
    by_contra! zero
    have off := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero zero))
    have add : C i ∪ (P i ∩ M) ⊆ P i := union_subset (sub i) inter_subset_left
    have cnt := card_le_card add
    rw [card_union_of_disjoint (off.mono_right inter_subset_right),c,p] at cnt
    unfold a at hi
    omega
  have cheap : value M (C i) < 2 := by
    have no : ¬ Disjoint (C i) M := fun dis => by
      rw [disjoint_iff_inter_eq_empty.mp dis,card_empty] at core
      omega
    unfold value
    rw [if_neg no]
    split <;> norm_num
  have hit (j) : 1 ≤ a j := by
    obtain ⟨Y,ys,_,le⟩ := ef i j
    by_contra! h
    have zero : P j ∩ M = ∅ := card_eq_zero.mp (show a j = 0 by omega)
    have dis : Disjoint Y M := (disjoint_iff_inter_eq_empty.mpr zero).mono_left ys
    have eq : value M Y = 2 := by simp [value,dis]
    linarith
  have sum : (∑ j ∈ univ.erase i, a j) + a i = n+1 := by
    rw [sum_erase_add _ _ (mem_univ _),total]
  have cnt : (∑ _j ∈ (univ : Finset (Fin n)).erase i, 1) = n-1 := by
    simp [card_erase_of_mem]
  have lb : (∑ _j ∈ (univ : Finset (Fin n)).erase i, 1) ≤
      ∑ j ∈ univ.erase i, a j := sum_le_sum (fun j _ => hit j)
  have ai : a i = 2 := by omega
  refine ⟨i,ai,?_,core⟩
  intro j ji
  change a j = 1
  by_contra no
  have st : (∑ _l ∈ (univ : Finset (Fin n)).erase i, 1) <
      ∑ l ∈ univ.erase i, a l :=
    sum_lt_sum (fun l _ => hit l) ⟨j,mem_erase.mpr ⟨ji,mem_univ _⟩,
      lt_of_le_of_ne (hit j) (Ne.symm no)⟩
  omega
end Pool3290
open Pool3290

theorem balanced_full_spare_obstruction {n m k : ℕ}
    (hk : 3 ≤ k) (hn : 2*k+1 ≤ n) (size : m = (k+1)*n)
    (M : Finset (Fin m)) (hm : M.card = n+1)
    (P C : Fin n → Finset (Fin m)) (p : ∀ i, (P i).card = k+1)
    (sep : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (cover : ∀ x, ∃ i, x ∈ P i)
    (sub : ∀ i, C i ⊆ P i) (c : ∀ i, (C i).card = k)
    (ef : Pool3290.fair k M P C) :
    ∃ i, (P i ∩ M).card = 2 ∧ (∀ j, j ≠ i → (P j ∩ M).card = 1) ∧
      Pool3290.value M (C i) = 0 ∧
      ∃ R ⊆ (univ.biUnion C)ᶜ, R.card = k+1 ∧ ∀ Y ⊆ R, Y.card = k →
        Pool3290.value M (C i) < Pool3290.value M Y := by
  classical
  obtain ⟨i,hi,ho,hc⟩ := Pool3290.profile hm p sep cover sub c ef
  have zero : Pool3290.value M (C i) = 0 := by
    have no : ¬Disjoint (C i) M := fun h => by
      rw [disjoint_iff_inter_eq_empty.mp h,card_empty] at hc; omega
    have miss : ¬ C i ⊆ M := by
      intro h
      have cnt := card_le_card (subset_inter (sub i) h)
      rw [c,hi] at cnt
      omega
    simp [Pool3290.value,no,miss]
  refine ⟨i,hi,ho,zero,?_⟩
  let F := (univ.biUnion C)ᶜ
  have num : F.card = n := by
    unfold F
    rw [card_compl,card_biUnion (fun i _ j _ ne => (sep i j ne).mono (sub i) (sub j)),
      Fintype.card_fin]
    simp only [c,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [size,add_mul,one_mul,mul_comm k n]; omega
  by_cases big : k+1 ≤ (F ∩ M).card
  · obtain ⟨R,hr,sz⟩ := exists_subset_card_eq big
    refine ⟨R,hr.trans inter_subset_left,sz,fun Y ys _ => ?_⟩
    have ym : Y ⊆ M := ys.trans (hr.trans inter_subset_right)
    rw [zero]
    unfold Pool3290.value
    rw [if_pos ym]
    split <;> norm_num
  have len : k+1 ≤ (F \ M).card := by
    rw [card_sdiff,inter_comm]
    omega
  obtain ⟨R,hr,sz⟩ := exists_subset_card_eq len
  refine ⟨R,hr.trans sdiff_subset,sz,fun Y ys _ => ?_⟩
  have off : Disjoint Y M := disjoint_left.mpr fun x hx => (mem_sdiff.mp (hr (ys hx))).2
  rw [zero]
  simp [Pool3290.value,off]
