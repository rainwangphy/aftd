import AFTD.Prelude

/-!
# balanced_triple_two_ranks_obstruction

Topic: fair_division   Node: 62b5b5b0437b

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Obstruction to replacing the owner condition of balanced_triple_threshold_pool by two matching bounds for overlapping colors. Experiment 91355, pool.md.

For every n ≥ 5 there are high and forbidden families of triples on 4n points such that no n disjoint triples are all high and no n disjoint triples are all forbidden. In every choice of n disjoint nonforbidden triples at least one triple has two distinct unused extensions to quartets with every triple high.
-/

open Finset
set_option maxHeartbeats 900000
namespace RankBarrier3369
variable {α : Type} [DecidableEq α]

lemma count {n c : ℕ} {F : Fin n → Finset α}
    (sep : ∀ i j, i ≠ j → Disjoint (F i) (F j)) (U : Finset α)
    (many : ∀ i, c ≤ (F i ∩ U).card) : n * c ≤ U.card := by
  let g := fun i => F i ∩ U
  have apart : ∀ i j, i ≠ j → Disjoint (g i) (g j) :=
    fun i j h => (sep i j h).mono inter_subset_left inter_subset_left
  have le := card_le_card (show univ.biUnion g ⊆ U from
    biUnion_subset.mpr (fun i _ => inter_subset_right))
  rw [card_biUnion (fun i _ j _ => apart i j)] at le
  have h := (sum_le_sum (s := univ) (f := fun _ => c) (g := fun i => (g i).card)
    (fun i _ => many i)).trans le
  simpa using h

lemma marks [Fintype α] {n : ℕ} (hn : 5 ≤ n) (len : Fintype.card α = 4*n) :
    ∃ U B : Finset α, U.card = 2*n-1 ∧ B.card = n-1 ∧ (U ∩ B).card = 2 := by
  obtain ⟨U,_,uc⟩ := exists_subset_card_eq
    (show 2*n-1 ≤ (univ : Finset α).card by rw [card_univ,len]; omega)
  obtain ⟨I,iu,ic⟩ := exists_subset_card_eq (show 2 ≤ U.card by omega)
  obtain ⟨J,hj,jc⟩ := exists_subset_card_eq
    (show n-3 ≤ (Uᶜ).card by rw [card_compl,len]; omega)
  have off : Disjoint U J := disjoint_left.mpr fun x hx h => mem_compl.mp (hj h) hx
  refine ⟨U,I ∪ J,uc,?_,?_⟩
  · rw [card_union_of_disjoint (off.mono_left iu)]
    omega
  · have eq : U ∩ (I ∪ J) = I := by
      ext x
      constructor
      · intro hx
        obtain ⟨a,b⟩ := mem_inter.mp hx
        exact (mem_union.mp b).resolve_right (disjoint_left.mp off a)
      · exact fun h => mem_inter.mpr ⟨iu h,mem_union_left _ h⟩
    rw [eq,ic]

end RankBarrier3369

theorem balanced_triple_two_ranks_obstruction (n : ℕ) (hn : 5 ≤ n) :
    ∃ H L : Finset (Fin (4*n)) → Prop,
      (∀ F : Fin n → Finset (Fin (4*n)), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
        (∃ i, ¬ H (F i)) ∧ (∃ i, ¬ L (F i))) ∧
      (∀ F : Fin n → Finset (Fin (4*n)), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, ¬ L (F i)) →
        ∃ j x y, x ≠ y ∧ (∀ i, x ∉ F i) ∧ (∀ i, y ∉ F i) ∧
          (∀ Y ⊆ insert x (F j), Y.card = 3 → H Y) ∧
           ∀ Y ⊆ insert y (F j), Y.card = 3 → H Y) := by
  classical
  obtain ⟨U,B,cu,cb,cub⟩ := RankBarrier3369.marks hn (Fintype.card_fin (4*n))
  let H := fun Y : Finset (Fin (4*n)) => 2 ≤ (Y ∩ U).card
  let L := fun Y : Finset (Fin (4*n)) => 1 ≤ (Y ∩ B).card
  refine ⟨H,L,?_,?_⟩
  · intro F _ sep
    constructor
    · by_contra! all
      have le := RankBarrier3369.count (c := 2) sep U all
      omega
    · by_contra! all
      have le := RankBarrier3369.count (c := 1) sep B all
      omega
  intro F card sep ok
  have avoid (i) (x) (hx : x ∈ B) : x ∉ F i := fun h =>
    ok i (card_pos.mpr ⟨x,mem_inter.mpr ⟨h,hx⟩⟩)
  have large : ∃ j, 2 ≤ (F j ∩ U).card := by
    by_contra! all
    have le := RankBarrier3369.count (c := 2) sep (U ∪ B)ᶜ (by
      intro i
      have lt := all i
      have eq := card_sdiff_add_card_inter (F i) U
      rw [card] at eq
      refine le_trans (show 2 ≤ (F i \ U).card by omega) (card_le_card ?_)
      intro x hx
      obtain ⟨mem,out⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨mem,mem_compl.mpr (fun h =>
        (mem_union.mp h).elim out (fun b => avoid i x b mem))⟩)
    rw [card_compl,Fintype.card_fin] at le
    have eq := card_union_add_card_inter U B
    omega
  obtain ⟨j,hj⟩ := large
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (U ∩ B).card by omega)
  have allHigh (z) (hz : z ∈ U ∩ B) (Y : Finset (Fin (4*n))) (sub : Y ⊆ insert z (F j)) (cy : Y.card = 3) : H Y := by
    have le := card_le_card (show Y \ U ⊆ F j \ U by
      intro a ha
      obtain ⟨m,out⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨(mem_insert.mp (sub m)).resolve_left
        (fun h => out (h.symm ▸ (mem_inter.mp hz).1)),out⟩)
    have eq := card_sdiff_add_card_inter (F j) U
    have ey := card_sdiff_add_card_inter Y U
    rw [card] at eq
    unfold H
    omega
  exact ⟨j,x,y,ne,fun i => avoid i x (mem_inter.mp hx).2,fun i => avoid i y (mem_inter.mp hy).2,
    allHigh x hx,allHigh y hy⟩
