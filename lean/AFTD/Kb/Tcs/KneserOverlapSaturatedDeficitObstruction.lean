import AFTD.Prelude
import AFTD.Kb.Tcs.KneserOverlapWindow

/-!
# kneser_overlap_saturated_deficit_obstruction

Topic: combinatorics   Node: fed9e579646f

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiments 94682, 94683, 94685, 94688, 94689.

In the family K of ten-subsets of {0,…,21} put T={17,…,21}. Let H consist of sets avoiding T together with sets containing 0 and having at most two elements of T. Then H is intersecting, each member of K outside H is disjoint from some member of H, and H is closed under replacements by members of K with at least as many elements in every initial segment. Let X consist of members of K meeting T in at least three points and let Y consist of members of K outside H disjoint from some member of X. Then X is contained in K outside H, |X|=262548 and |Y|≤185900. For every natural a<10, |X|−|Y| exceeds the sum of binomial(2a+1,j) times binomial(22−(2a+1),10−j) over natural j with j+2≤a.
-/

open Finset in
theorem kneser_overlap_saturated_deficit_obstruction :
    let K := (range 22).powersetCard 10
    let T := range 22 \ range 17
    let H := K.filter fun P => (P ∩ T).card = 0 ∨ (0 ∈ P ∧ (P ∩ T).card ≤ 2)
    let X := K.filter fun P => 3 ≤ (P ∩ T).card
    let Y := (K \ H).filter fun Q => ∃ P ∈ X, Disjoint P Q
    (∀ P ∈ H, ∀ Q ∈ H, ¬Disjoint P Q) ∧
    (∀ P ∈ K \ H, ∃ Q ∈ H, Disjoint P Q) ∧
    (∀ P ∈ H, ∀ Q ∈ K,
      (∀ j ≤ 22, (P ∩ range j).card ≤ (Q ∩ range j).card) → Q ∈ H) ∧
    X ⊆ K \ H ∧ X.card = 262548 ∧ Y.card ≤ 185900 ∧
    ∀ a < 10, Y.card + (∑ j ∈ range (a+1-2), Nat.choose (2*a+1) j *
      Nat.choose (22-(2*a+1)) (10-j)) < X.card := by
  intro K T H X Y
  have sub : range 17 ⊆ range 22 := range_mono (by decide)
  have tc : T.card = 5 := by
    unfold T
    rw [card_sdiff_of_subset sub,card_range,card_range]
  have zd : 0 ∉ T := fun h => (mem_sdiff.mp h).2 (by decide)
  have dj : Disjoint (range 17) T := disjoint_sdiff_self_right
  have sizes (P) (h : P ∈ K) : (P ∩ range 17).card + (P ∩ T).card = 10 := by
    obtain ⟨a,b⟩ := mem_powersetCard.mp h
    rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right dj)),← inter_union_distrib_left]
    unfold T
    rw [union_sdiff_of_subset sub,inter_eq_left.mpr a,b]
  have hit (P) (hp : P ∈ H) (Q) (hq : Q ∈ H) : ¬ Disjoint P Q := by
    intro d
    obtain ⟨p,v⟩ := mem_filter.mp hp
    obtain ⟨q,w⟩ := mem_filter.mp hq
    have le := card_le_card (union_subset
      (show P ∩ range 17 ⊆ range 17 from inter_subset_right)
      (show Q ∩ range 17 ⊆ range 17 from inter_subset_right))
    rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
      (disjoint_of_subset_right inter_subset_left d)),card_range] at le
    have := sizes P p
    have := sizes Q q
    have bad : 0 ∈ P ∧ 0 ∈ Q := by
      rcases v with v | ⟨r,v⟩ <;> rcases w with w | ⟨s,w⟩
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      exact ⟨r,s⟩
    exact disjoint_left.mp d bad.1 bad.2
  have sat (P) (h : P ∈ K \ H) : ∃ Q ∈ H, Disjoint P Q := by
    obtain ⟨p,no⟩ := mem_sdiff.mp h
    have sz := sizes P p
    have av := card_sdiff_add_card_inter (range 17) P
    rw [inter_comm,card_range] at av
    have out : 0 < (P ∩ T).card := Nat.pos_of_ne_zero
      (fun eq => no (mem_filter.mpr ⟨p,Or.inl eq⟩))
    have mk (Q : Finset ℕ) (hq : Q ⊆ range 22 \ P) (c : Q.card = 10)
        (hQ : (Q ∩ T).card = 0 ∨ (0 ∈ Q ∧ (Q ∩ T).card ≤ 2)) :
        ∃ Q ∈ H, Disjoint P Q :=
      ⟨Q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hq.trans sdiff_subset,c⟩,hQ⟩,
        disjoint_left.mpr fun _ u v => (mem_sdiff.mp (hq v)).2 u⟩
    by_cases big : 3 ≤ (P ∩ T).card
    · obtain ⟨Q,hq,c⟩ := exists_subset_card_eq (show 10 ≤ (range 17 \ P).card by omega)
      have u := hq.trans (show range 17 \ P ⊆ range 17 from sdiff_subset)
      exact mk Q (hq.trans (sdiff_subset_sdiff sub Subset.rfl)) c
        (Or.inl (by rw [disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left u dj),card_empty]))
    have z : 0 ∉ P := fun m => no (mem_filter.mpr ⟨p,Or.inr ⟨m,by omega⟩⟩)
    have sing : ({0} : Finset ℕ) ⊆ range 17 \ P :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨by decide,z⟩)
    obtain ⟨A,zA,ha,ac⟩ := exists_subsuperset_card_eq sing
      (show ({0} : Finset ℕ).card ≤ 8 by decide) (by omega)
    have tv := card_sdiff_add_card_inter T P
    rw [inter_comm] at tv
    obtain ⟨B,hb,bc⟩ := exists_subset_card_eq (show 2 ≤ (T \ P).card by omega)
    have a := ha.trans (show range 17 \ P ⊆ range 17 from sdiff_subset)
    have b := hb.trans (show T \ P ⊆ T from sdiff_subset)
    refine mk (A ∪ B) (union_subset (ha.trans (sdiff_subset_sdiff sub Subset.rfl))
      (hb.trans (sdiff_subset_sdiff sdiff_subset Subset.rfl))) ?_
        (Or.inr ⟨mem_union_left _ (singleton_subset_iff.mp zA),?_⟩)
    · rw [card_union_of_disjoint (disjoint_of_subset_left a (disjoint_of_subset_right b dj)),ac,bc]
    · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left a dj),
        empty_union,inter_eq_left.mpr b,bc]
  have shift (P) (hp : P ∈ H) (Q) (hq : Q ∈ K)
      (le : ∀ j ≤ 22, (P ∩ range j).card ≤ (Q ∩ range j).card) : Q ∈ H := by
    obtain ⟨p,v⟩ := mem_filter.mp hp
    have order := le 17 (by decide)
    have := sizes P p
    have := sizes Q hq
    refine mem_filter.mpr ⟨hq,?_⟩
    rcases v with v | ⟨m,v⟩
    · exact Or.inl (by omega)
    have z := le 1 (by decide)
    have nz : 0 < (P ∩ range 1).card :=
      card_pos.mpr ⟨0,mem_inter.mpr ⟨m,by decide⟩⟩
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le nz z)
    obtain ⟨q,u⟩ := mem_inter.mp hi
    have := mem_range.mp u
    have e : i = 0 := by omega
    exact Or.inr ⟨e ▸ q,by omega⟩
  have xs : X ⊆ K \ H := by
    intro P hp
    obtain ⟨p,t⟩ := mem_filter.mp hp
    refine mem_sdiff.mpr ⟨p,fun h => ?_⟩
    rcases (mem_filter.mp h).2 with a | a <;> omega
  have xc : X.card = 262548 := by
    have e : X = K.filter fun P => (P ∩ T).card ∈ Icc 3 5 := by
      ext P
      have top := card_le_card (show P ∩ T ⊆ T from inter_subset_right)
      simp only [X,mem_filter,mem_Icc]
      simp only [and_iff_left (show (P ∩ T).card ≤ 5 by omega)]
    rw [e]
    unfold K
    rw [kneser_overlap_window _ T _ sdiff_subset _ (by intro i hi; have := mem_Icc.mp hi; omega),
      card_range,tc]
    decide +kernel
  have yc : Y.card ≤ 185900 := by
    have u : T ⊆ (range 22).erase 0 := by
      intro i hi
      exact mem_erase.mpr ⟨fun e => zd (e ▸ hi), (mem_sdiff.mp hi).1⟩
    have y : Y ⊆ (((range 22).erase 0).powersetCard 10).filter
        fun Q => (Q ∩ T).card ∈ Icc 1 2 := by
      intro Q h
      obtain ⟨q,P,hp,d⟩ := mem_filter.mp h
      obtain ⟨q,no⟩ := mem_sdiff.mp q
      have large := (mem_filter.mp hp).2
      have le := card_le_card (union_subset
        (show P ∩ T ⊆ T from inter_subset_right) (show Q ∩ T ⊆ T from inter_subset_right))
      rw [card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
        (disjoint_of_subset_right inter_subset_left d))] at le
      have bound : (Q ∩ T).card ≤ 2 := by omega
      have nz : (Q ∩ T).card ≠ 0 := fun eq => no (mem_filter.mpr ⟨q,Or.inl eq⟩)
      have z : 0 ∉ Q := fun m => no (mem_filter.mpr ⟨q,Or.inr ⟨m,bound⟩⟩)
      obtain ⟨a,b⟩ := mem_powersetCard.mp q
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,b⟩,mem_Icc.mpr ⟨by omega,bound⟩⟩
      intro i hi
      exact mem_erase.mpr ⟨fun e => z (e ▸ hi),a hi⟩
    apply (card_le_card y).trans
    rw [kneser_overlap_window _ _ _ u _ (by intro i hi; have := mem_Icc.mp hi; omega),
      card_erase_of_mem (by decide),card_range,tc]
    decide +kernel
  refine ⟨hit,sat,shift,xs,xc,yc,?_⟩
  intro a ha
  have lt : 185900 + (∑ j ∈ range (a+1-2), Nat.choose (2*a+1) j *
      Nat.choose (22-(2*a+1)) (10-j)) < 262548 := by
    interval_cases a <;> decide +kernel
  omega
