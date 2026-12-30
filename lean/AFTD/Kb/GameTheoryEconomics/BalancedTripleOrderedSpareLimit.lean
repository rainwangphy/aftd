import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleTwoRanksObstruction

/-!
# balanced_triple_ordered_spare_limit

Topic: fair_division   Node: c2664e31676e

Provenance: helper lemma. IN-3445, OP-3985, Balanced Fair Division, arXiv:2612.29275 §7. Towards balanced_triple_disjoint_rank_single_bad for four items per owner. Experiment 93025. Refutes testing every available point at the time of selection. The one-spare question tests only the final unused points.

There are disjoint A,B on 16 points with sizes 3,10 respectively. Write H for sets meeting A and L for subsets of B. These predicates are disjoint and neither holds on all four rows of a matching of four triples. In every ordered matching of four triples outside L, some row has two distinct points missed by all rows up to and including it, each of which makes all triples of the resulting quartet belong to H.
-/

/-!
OP-3985, IN-3445. Experiment 93025. An obstruction to testing every
point still available when a row is selected in an ordered packing.
The two ranks are counted as in balanced_triple_two_ranks_obstruction.
-/

open Finset
set_option maxHeartbeats 650000 in

theorem balanced_triple_ordered_spare_limit :
    ∃ A B : Finset (Fin 16), A.card = 3 ∧ B.card = 10 ∧ Disjoint A B ∧
      let H := fun e : Finset (Fin 16) => 1 ≤ (e ∩ A).card
      let L := fun e : Finset (Fin 16) => e ⊆ B
      (∀ e, H e → ¬ L e) ∧
      (∀ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
        (∃ i, ¬ H (F i)) ∧ (∃ i, ¬ L (F i))) ∧
      (∀ F : Fin 4 → Finset (Fin 16), (∀ i, (F i).card = 3) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) → (∀ i, ¬ L (F i)) →
        ∃ j x y, x ≠ y ∧ (∀ i ≤ j, x ∉ F i) ∧ (∀ i ≤ j, y ∉ F i) ∧
          (∀ T ⊆ insert x (F j), T.card = 3 → H T) ∧
           ∀ T ⊆ insert y (F j), T.card = 3 → H T) := by
  classical
  obtain ⟨A,_,ca⟩ := exists_subset_card_eq
    (show 3 ≤ (univ : Finset (Fin 16)).card by simp)
  obtain ⟨B,sub,cb⟩ := exists_subset_card_eq
    (show 10 ≤ Aᶜ.card by rw [card_compl,Fintype.card_fin,ca]; omega)
  have ab : Disjoint A B := disjoint_left.mpr fun _ ha hb => mem_compl.mp (sub hb) ha
  refine ⟨A,B,ca,cb,ab,?_⟩
  intro H L
  refine ⟨?_,?_,?_⟩
  · intro e high low
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ A).card from high)
    obtain ⟨he,ha⟩ := mem_inter.mp hx
    exact disjoint_left.mp ab ha (low he)
  · intro F size sep
    constructor
    · by_contra! h
      have c := RankBarrier3369.count (c := 1) sep A h
      omega
    · by_contra! h
      have c := RankBarrier3369.count (c := 3) sep B (by
        intro i
        rw [inter_eq_left.mpr (show F i ⊆ B from h i),size])
      omega
  intro F size sep ok
  have meet : ∃ i, H (F i) := by
    by_contra! none
    have c := RankBarrier3369.count (c := 1) sep (A ∪ B)ᶜ (by
      intro i
      obtain ⟨x,hx,xb⟩ := not_subset.mp (show ¬ F i ⊆ B from ok i)
      have xa : x ∉ A := fun h => none i (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,h⟩⟩)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_compl.mpr
        (fun h => (mem_union.mp h).elim xa xb)⟩⟩)
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint ab,ca,cb] at c
    omega
  obtain ⟨i,hi⟩ := meet
  obtain ⟨j,hj,first⟩ := exists_min_image (univ.filter (fun k => H (F k))) id
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hit : 1 ≤ (F j ∩ A).card := (mem_filter.mp hj).2
  have left := card_sdiff_add_card_inter (F j) A
  rw [size] at left
  have high (x : Fin 16) (hx : x ∈ A ∨ 2 ≤ (F j ∩ A).card)
      (T : Finset (Fin 16)) (ht : T ⊆ insert x (F j)) (ct : T.card = 3) : H T := by
    have bound : (T \ A).card ≤ 2 := by
      rcases hx with ha | two
      · have le := card_le_card (show T \ A ⊆ F j \ A by
          intro a h
          obtain ⟨at',out⟩ := mem_sdiff.mp h
          exact mem_sdiff.mpr ⟨(mem_insert.mp (ht at')).resolve_left
            (fun e => out (e.symm ▸ ha)),out⟩)
        omega
      · have le := card_le_card (show T \ A ⊆ insert x (F j \ A) by
          intro a h
          obtain ⟨at',out⟩ := mem_sdiff.mp h
          exact mem_insert.mpr ((mem_insert.mp (ht at')).imp_right
            (fun m => mem_sdiff.mpr ⟨m,out⟩)))
        have add := card_insert_le x (F j \ A)
        omega
    have s := card_sdiff_add_card_inter T A
    change 1 ≤ (T ∩ A).card
    omega
  by_cases two : 2 ≤ (F j ∩ A).card
  · have enough : 1 < (univ.biUnion F)ᶜ.card := by
      rw [card_compl,Fintype.card_fin,card_biUnion (fun i _ k _ => sep i k)]
      simp [size]
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp enough
    have free (a) (ha : a ∈ (univ.biUnion F)ᶜ) (k : Fin 4) (_ : k ≤ j) : a ∉ F k :=
      fun h => mem_compl.mp ha (mem_biUnion.mpr ⟨k,mem_univ _,h⟩)
    exact ⟨j,x,y,ne,free x hx,free y hy,high x (.inr two),high y (.inr two)⟩
  have enough : 1 < (A \ F j).card := by
    have s := card_sdiff_add_card_inter A (F j)
    rw [inter_comm] at s
    omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp enough
  have free (a) (ha : a ∈ A \ F j) (k) (le : k ≤ j) : a ∉ F k := by
    intro h
    obtain ⟨mem,out⟩ := mem_sdiff.mp ha
    have ge : j ≤ k := first k (mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨a,mem_inter.mpr ⟨h,mem⟩⟩⟩)
    exact out ((le_antisymm le ge) ▸ h)
  exact ⟨j,x,y,ne,free x hx,free y hy,high x (.inl (mem_sdiff.mp hx).1),
    high y (.inl (mem_sdiff.mp hy).1)⟩
