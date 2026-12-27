import AFTD.Prelude

/-!
# ejr_level_two_cap_gap

Topic: social_choice   Node: 3bb5e8951195

Provenance: helper lemma. OP-22, arXiv:2007.01795 Q2. Obstruction to proving ejr_two_level_bridge by requesting one set of jointly approved candidates per step. Experiments 83707 and 83710.

There are three subsets R i of 21 candidates with pairwise intersection of size one, each having two designated three-element subsets D i j. Some six candidates W include a candidate c belonging to at least one of each pair of distinct R sets and give each R set at least three members of W. Yet there are no six candidate sets X t meeting both of the following conditions. X 0 must be contained in at least one of every pair of distinct R sets. For each i and j, at least two of the X t have size at least two and are contained in R i, or at least one X t has size at least three and is contained in D i j.
-/

open Finset
namespace EJRGapJob

private def B : Fin 3 → Fin 2 → Finset (Fin 21) :=
  ![![{3,4,5},{6,7,8}], ![{9,10,11},{12,13,14}], ![{15,16,17},{18,19,20}]]
private def A : Fin 3 → Finset (Fin 21) :=
  ![{0,1,3,4,5,6,7,8},{0,2,9,10,11,12,13,14},{1,2,15,16,17,18,19,20}]
private def C : Finset (Fin 21) := {0,1,2,3,9,15}

end EJRGapJob

open EJRGapJob in
set_option maxHeartbeats 1500000 in

theorem ejr_level_two_cap_gap :
    ∃ (R : Fin 3 → Finset (Fin 21)) (D : Fin 3 → Fin 2 → Finset (Fin 21))
      (W : Finset (Fin 21)) (c : Fin 21),
      (∀ i j, i ≠ j → (R i ∩ R j).card = 1) ∧
      (∀ i j, (D i j).card = 3 ∧ D i j ⊆ R i) ∧
      W.card = 6 ∧ c ∈ W ∧ (∀ i j, i ≠ j → c ∈ R i ∨ c ∈ R j) ∧
      (∀ i, 3 ≤ (R i ∩ W).card) ∧
      ¬ ∃ X : Fin 6 → Finset (Fin 21),
        (∀ i j, i ≠ j → X 0 ⊆ R i ∨ X 0 ⊆ R j) ∧
        ∀ i j, 2 ≤ (univ.filter fun t => 2 ≤ (X t).card ∧ X t ⊆ R i).card ∨
          ∃ t, 3 ≤ (X t).card ∧ X t ⊆ D i j := by
  have single : ∀ i j, i ≠ j → (A i ∩ A j).card = 1 := by decide +kernel
  have incl : ∀ i j, (B i j).card = 3 ∧ B i j ⊆ A i := by decide +kernel
  have sep : ∀ i, (B i 0 ∩ B i 1).card = 0 := by decide +kernel
  refine ⟨A,B,C,0,single,incl,by decide,by decide,by decide,by decide,?_⟩
  rintro ⟨X,first,hits⟩
  let T := fun i => univ.filter fun t => 2 ≤ (X t).card ∧ X t ⊆ A i
  have one (t) (i j) (ne : i ≠ j) (large : 2 ≤ (X t).card) (hi : X t ⊆ A i)
      (hj : X t ⊆ A j) : False := by
    have wrong := large.trans (card_le_card (subset_inter hi hj))
    rw [single i j ne] at wrong
    omega
  have many (i) : 2 ≤ (T i).card := by
    by_contra fail
    obtain ⟨u,lu,hu⟩ := (hits i 0).resolve_left fail
    obtain ⟨v,lv,hv⟩ := (hits i 1).resolve_left fail
    apply fail
    apply one_lt_card.mpr
    refine ⟨u,mem_filter.mpr ⟨mem_univ _,by omega,hu.trans (incl i 0).2⟩,
      v,mem_filter.mpr ⟨mem_univ _,by omega,hv.trans (incl i 1).2⟩,?_⟩
    rintro rfl
    have z := lu.trans (card_le_card (subset_inter hu hv))
    rw [sep] at z
    omega
  have dis : (↑(univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint T := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro t hi hj
    exact one t i j ne (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  have sub : univ.biUnion T ⊆ (univ.erase (0 : Fin 6)) := by
    intro t ht
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    obtain ⟨_,large,inc⟩ := mem_filter.mp hi
    have oth : ∀ i : Fin 3, ∃ j k, j ≠ k ∧ i ≠ j ∧ i ≠ k := by decide
    obtain ⟨j,k,jk,ij,ik⟩ := oth i
    rcases first j k jk with x|x
    · exact one 0 i j ij large inc x
    · exact one 0 i k ik large inc x
  have z := card_le_card sub
  rw [card_biUnion dis] at z
  have q := (sum_le_sum (s := univ) (fun i _ => many i)).trans z
  exact (by decide : ¬ (∑ _ : Fin 3, (2 : ℕ)) ≤ (univ.erase (0 : Fin 6)).card) q
