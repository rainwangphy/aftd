import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_two_wins_common_deletion_bound

Topic: fair_division   Node: 52c12182df8c

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Estimates towards mms_four_distinct_failure_bound. See state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2502.05141, Theorem 3 on the mixed ordinal problem.

Two rows each have n classes with monotone self-dual winning rules. The classes of the second row are disjoint. Take n pairwise disjoint sets to delete. At most 6n² triples consisting of one label from each row and a deletion index fail to pack both wins disjointly outside the deleted set.
-/

set_option maxHeartbeats 2000000
namespace MmsTrio
open Classical Finset
noncomputable section
variable {α : Type} [DecidableEq α] {n : ℕ}

def trimmed (x y : Rule α) (R : Finset α) :=
  ∃ S T, x.W S ∧ y.W T ∧ Disjoint S T ∧ Disjoint S R ∧ Disjoint T R

lemma forced {x y : Rule α} {R Q : Finset α} (bad : ¬trimmed x y R)
    (low : ¬y.W (R ∪ Q)) : x.W (R ∪ (y.C \ Q)) := by
  by_contra e
  have a := rest x e
  have b := rest y low
  refine bad ⟨_,_,a,b,?_,(off _ _).mono_right subset_union_left,
    (off _ _).mono_right subset_union_left⟩
  apply disjoint_left.mpr
  simp only [mem_sdiff,mem_union]
  tauto

lemma guard (y : Rule α) (R : Fin n → Finset α)
    (dis : Pairwise fun i j => Disjoint (R i) (R j)) :
    ∃ S : Finset (Fin n), S.card ≤ 2 ∧ ∀ i ∉ S, ∀ j ∉ S, ¬y.W (R i ∪ R j) := by
  by_cases h : ∃ i j, y.W (R i ∪ R j)
  case neg =>
    push Not at h
    exact ⟨∅,by simp,fun i _ j _ => h i j⟩
  obtain ⟨k,l,a⟩ := h
  refine ⟨{k,l},(card_insert_le ..).trans (by simp),?_⟩
  intro i hi j hj b
  simp only [mem_insert,mem_singleton,not_or] at hi hj
  apply clash y b a
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨dis hi.1,dis hi.2⟩,⟨dis hj.1,dis hj.2⟩⟩

def cuts (x : Rule α) (R : Fin n → Finset α) (y : Rule α) :=
  univ.filter fun i => ¬trimmed x y (R i)

lemma single_large (x : Rule α) (Y : Row α n) (R : Fin n → Finset α)
    (dis : Pairwise fun i j => Disjoint (R i) (R j))
    {k l : Fin n} (hk : 6 ≤ (cuts x R (Y.atL k)).card)
    (hl : 6 ≤ (cuts x R (Y.atL l)).card) : k = l := by
  by_contra ne
  obtain ⟨A,sa,la⟩ := guard (Y.atL k) R dis
  obtain ⟨B,sb,lb⟩ := guard (Y.atL l) R dis
  have su : (A ∪ B).card ≤ 4 := (card_union_le _ _).trans (by omega)
  obtain ⟨i,hi,ni⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt su (lt_of_lt_of_le (by decide) hk))
  have sv : (insert i (A ∪ B)).card ≤ 5 := (card_insert_le ..).trans (by omega)
  obtain ⟨j,hj,nj⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt sv (lt_of_lt_of_le (by decide) hl))
  simp only [mem_insert,mem_union,not_or] at ni nj
  have a := forced (mem_filter.mp hi).2 (la _ ni.1 _ nj.2.1)
  have b := forced (mem_filter.mp hj).2 (lb _ nj.2.2 _ ni.2)
  apply clash x a b
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  exact ⟨⟨dis (Ne.symm nj.1),(off _ _).symm⟩,⟨off _ _,(Y.sep _ _ ne).mono sdiff_subset sdiff_subset⟩⟩

lemma cut_sum (x : Rule α) (Y : Row α n) (R : Fin n → Finset α)
    (dis : Pairwise fun i j => Disjoint (R i) (R j)) :
    ∑ j, (cuts x R (Y.atL j)).card ≤ 6*n := by
  let B := univ.filter fun j => 6 ≤ (cuts x R (Y.atL j)).card
  have sm : B.card ≤ 1 := card_le_one.mpr fun _ h _ g =>
    single_large x Y R dis (mem_filter.mp h).2 (mem_filter.mp g).2
  have c (j) : (cuts x R (Y.atL j)).card ≤ 5 + if j ∈ B then n else 0 := by
    split
    · have a := card_le_univ (cuts x R (Y.atL j))
      rw [Fintype.card_fin] at a
      omega
    next h =>
      have t : ¬6 ≤ (cuts x R (Y.atL j)).card :=
        fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      omega
  have e := sum_le_sum (s:=univ) fun j _ => c j
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,card_univ,Fintype.card_fin,
    filter_mem_eq_inter,univ_inter,smul_eq_mul,smul_eq_mul] at e
  exact e.trans (by nlinarith [Nat.mul_le_mul_right n sm])

end
end MmsTrio

open Finset

theorem mms_two_wins_common_deletion_bound {α : Type} [DecidableEq α] (n : ℕ)
    (C D R : Fin n → Finset α)
    (W V : Fin n → Finset α → Prop)
    (dy : Pairwise fun j k => Disjoint (D j) (D k))
    (dr : Pairwise fun i j => Disjoint (R i) (R j))
    (hx : ∀ i, mms_self_dual (C i) (W i))
    (hy : ∀ j, mms_self_dual (D j) (V j))
    (E : Finset (Fin n × Fin n × Fin n))
    (bad : ∀ p ∈ E, ¬∃ A B, W p.1 A ∧ V p.2.1 B ∧ Disjoint A B ∧
      Disjoint A (R p.2.2) ∧ Disjoint B (R p.2.2)) :
    E.card ≤ 6*n^2 := by
  classical
  let X (i) : MmsTrio.Rule α := ⟨C i,W i,hx i⟩
  let Y := MmsTrio.make n D V dy hy
  let F (i) := E.filter fun p => p.1 = i
  have e : E.card = ∑ i, (F i).card :=
    card_eq_sum_card_fiberwise (f:=fun p : MmsTrio.Triple n => p.1) (fun _ _ => mem_univ _)
  have le (i) : (F i).card ≤ 6*n := by
    have v : (F i).card = ∑ j, ((F i).filter fun p => p.2.1 = j).card :=
      card_eq_sum_card_fiberwise (f:=fun p : MmsTrio.Triple n => p.2.1) (fun _ _ => mem_univ _)
    rw [v]
    apply le_trans _ (MmsTrio.cut_sum (X i) Y R dr)
    apply sum_le_sum
    intro j _
    refine card_le_card_of_injOn (fun p => p.2.2) ?_ ?_
    · intro p hp
      obtain ⟨a,b⟩ := mem_filter.mp hp
      obtain ⟨h,r⟩ := mem_filter.mp a
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [←r,←b]
      exact bad _ h
    intro p hp r hr u
    obtain ⟨a,b⟩ := mem_filter.mp hp
    obtain ⟨c,d⟩ := mem_filter.mp hr
    exact Prod.ext ((mem_filter.mp a).2.trans (mem_filter.mp c).2.symm)
      (Prod.ext (b.trans d.symm) u)
  rw [e]
  have z := sum_le_sum (s:=univ) fun i _ => le i
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at z
  exact z.trans_eq (by ring)
