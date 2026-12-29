import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleTwoRanksObstruction

/-!
# balanced_reserve_price_barrier

Topic: fair_division   Node: 5b08dd95c761

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiments 91488 and 91492. After relaxing the original cutoffs from balanced_reserved_proposal_obstruction to just final rival extensions, one-at-a-time improvement of the reserved set can still decrease matching rank. See reserved.md.

Let n ≥ 2. Choose n distinguished items B including x. Give sets avoiding B value two, those containing x zero, and other sets one. Take disjoint sets T of reserved items and Z of spares, n each, and n disjoint pairs outside them. Test all but at most one spare per pair, with at least one pair tested against every spare. A reserved item a pays at a pair if the triple obtained by adjoining a is worth at least the minimum triple value inside each tested pair plus spare plus any reserved item. If T has fewer than n items outside B, a pays precisely when either T=B and a differs from x, or T differs from B and the triple it gives at that pair avoids B.
-/

open Finset
set_option maxHeartbeats 800000
namespace Reserve3369
variable {α : Type} [DecidableEq α] {T Z B : Finset α}
    {n : ℕ} {P : Fin n → Finset α} {test : Fin n → α → Prop}

def score (B : Finset α) (x : α) (Y : Finset α) : ℕ :=
  if Disjoint Y B then 2 else if x ∈ Y then 0 else 1

lemma active (b : B.card = n) (t : T.card = n) (z : Z.card = n)
    (lt : (T \ B).card < n) (tz : Disjoint T Z)
    (off : ∀ i, Disjoint (P i) T ∧ Disjoint (P i) Z)
    (ap : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (full : ∃ i, ∀ y ∈ Z, test i y)
    (few : ∀ i, ∀ y ∈ Z, ∀ w ∈ Z, ¬ test i y → ¬ test i w → y = w) :
    ∃ i, Disjoint (P i) B ∧ ∃ y ∈ Z, y ∉ B ∧ test i y := by
  have h := card_sdiff_add_card_inter T B
  have h' := card_sdiff_add_card_inter B T
  rw [inter_comm B T] at h'
  have bz : Z ∩ B ⊆ B \ T := fun _ a => mem_sdiff.mpr ⟨(mem_inter.mp a).2,
    disjoint_right.mp tz (mem_inter.mp a).1⟩
  have ub := card_le_card bz
  have u := card_sdiff_add_card_inter Z B
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Z \ B).card by omega)
  have someRow : ∃ i, Disjoint (P i) B := by
    by_contra! no
    have c := RankBarrier3369.count (c := 1) ap (B \ T) (by
      intro i
      obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp (no i)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨hb,disjoint_left.mp (off i).1 hx⟩⟩⟩)
    omega
  obtain ⟨i,clean⟩ := someRow
  by_cases yes : ∃ y ∈ Z, y ∉ B ∧ test i y
  · exact ⟨i,clean,yes⟩
  push Not at yes
  have small : (Z \ B).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro y hy w hw
    obtain ⟨q,r⟩ := mem_sdiff.mp hy
    obtain ⟨s,v⟩ := mem_sdiff.mp hw
    exact few i y q w s (yes y q r) (yes w s v)
  have eq : Z ∩ B = B \ T := eq_of_subset_of_card_le bz (by omega)
  obtain ⟨j,g⟩ := full
  obtain ⟨az,ab⟩ := mem_sdiff.mp ha
  refine ⟨j,disjoint_left.mpr ?_,a,az,ab,g _ az⟩
  intro x hx hb
  have m : x ∈ B \ T := mem_sdiff.mpr ⟨hb,disjoint_left.mp (off j).1 hx⟩
  rw [← eq] at m
  exact disjoint_left.mp (off j).2 hx (mem_inter.mp m).1

end Reserve3369

theorem balanced_reserve_price_barrier {α : Type} [DecidableEq α]
    (n : ℕ) (hn : 2 ≤ n)
    (B : Finset α) (x : α) (xm : x ∈ B) (b : B.card = n)
    (T Z : Finset α) (P : Fin n → Finset α)
    (t : T.card = n) (z : Z.card = n) (lt : (T \ B).card < n) (tz : Disjoint T Z)
    (pair : ∀ i, (P i).card = 2)
    (off : ∀ i, Disjoint (P i) T ∧ Disjoint (P i) Z)
    (ap : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (test : Fin n → α → Prop) (full : ∃ i, ∀ y ∈ Z, test i y)
    (few : ∀ i, ∀ y ∈ Z, ∀ w ∈ Z, ¬ test i y → ¬ test i w → y = w) :
    ∀ i, ∀ a ∈ T,
      (∀ j, ∀ y ∈ Z, test j y → ∀ d ∈ T, ∃ W ⊆ insert d (insert y (P j)),
        W.card = 3 ∧ Reserve3369.score B x W ≤ Reserve3369.score B x (insert a (P i))) ↔
      (T = B ∧ a ≠ x) ∨ (T ≠ B ∧ a ∉ B ∧ Disjoint (P i) B) := by
  obtain ⟨j,clean,y,yz,yb,live⟩ := Reserve3369.active b t z lt tz off ap full few
  have q : Disjoint (insert y (P j)) B := disjoint_left.mpr fun _ h =>
    (mem_insert.mp h).elim (fun eq => eq.symm ▸ yb) (fun h => disjoint_left.mp clean h)
  have c (i) (d) (hd : d ∈ T) : (insert d (P i)).card = 3 := by
    rw [card_insert_of_notMem (disjoint_right.mp (off i).1 hd),pair]
  intro i a ha
  by_cases eq : T = B
  · subst T
    have f : x ∉ P i := disjoint_right.mp (off i).1 xm
    have nd : ¬ Disjoint (insert a (P i)) B := fun h => disjoint_left.mp h (mem_insert_self ..) ha
    have eqv : Reserve3369.score B x (insert a (P i)) = if x = a then 0 else 1 := by
      simp [Reserve3369.score,nd,f]
    rw [eqv]
    simp only [ne_eq,not_true_eq_false,false_and,or_false,true_and]
    constructor
    · intro pay ne
      subst a
      obtain ⟨d,hd,dx⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset α).card < B.card by rw [card_singleton]; omega)
      obtain ⟨W,sw,_,s⟩ := pay j y yz live d hd
      have nx : x ∉ W := by
        intro hx
        rcases mem_insert.mp (sw hx) with rfl|h
        · exact dx (mem_singleton_self _)
        exact disjoint_left.mp q h xm
      simp only [Reserve3369.score,if_neg nx,if_true] at s
      split at s <;> omega
    · intro ne k u _ _ d hd
      refine ⟨insert d (P k),insert_subset_insert _ (subset_insert ..),c _ _ hd,?_⟩
      have notd : ¬ Disjoint (insert d (P k)) B :=
        fun h => disjoint_left.mp h (mem_insert_self ..) hd
      simp only [Reserve3369.score,if_neg notd,if_neg (Ne.symm ne)]
      split <;> decide
  · simp only [eq,false_and,false_or,ne_eq,not_false_eq_true,true_and]
    constructor
    · intro pay
      obtain ⟨d,hd,db⟩ := not_subset.mp (show ¬ T ⊆ B from
        fun h => eq (eq_of_subset_of_card_le h (by omega)))
      obtain ⟨W,sw,_,s⟩ := pay j y yz live d hd
      have dw : Disjoint W B := disjoint_left.mpr fun _ h =>
        (mem_insert.mp (sw h)).elim (fun e => e.symm ▸ db) (fun h => disjoint_left.mp q h)
      have dg : Disjoint (insert a (P i)) B := by
        by_contra no
        simp only [Reserve3369.score,if_pos dw,if_neg no] at s
        split at s <;> omega
      exact ⟨disjoint_left.mp dg (mem_insert_self ..),dg.mono_left (subset_insert ..)⟩
    · rintro ⟨ab,pb⟩ k u _ _ d hd
      refine ⟨insert d (P k),insert_subset_insert _ (subset_insert ..),c _ _ hd,?_⟩
      have dg : Disjoint (insert a (P i)) B := disjoint_left.mpr fun _ h =>
        (mem_insert.mp h).elim (fun e => e.symm ▸ ab) (fun h => disjoint_left.mp pb h)
      simp only [Reserve3369.score,if_pos dg]
      split_ifs <;> decide
