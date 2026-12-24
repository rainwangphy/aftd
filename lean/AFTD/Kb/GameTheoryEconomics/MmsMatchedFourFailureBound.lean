import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTwoWinsCommonDeletionBound
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_matched_four_failure_bound

Topic: fair_division   Node: 91d49932c15b

Provenance: helper lemma. OP-4106, session 4 of subadditive_half_mms. Estimates towards mms_four_distinct_failure_bound. See state/campaigns/subadditive_half_mms/session4.md. Compare arXiv:2502.05141, Theorem 3 on the mixed ordinal problem.

Four rows each have n classes with monotone self-dual winning rules. In each row except possibly the first, the n classes are pairwise disjoint. Count quadruples with the same label index in the last two rows, requiring the two predicates at this index to differ. At most 30n² such tuples lack four pairwise disjoint wins.
-/

set_option maxHeartbeats 2000000
namespace MmsTrio
open Classical Finset
noncomputable section

variable {α : Type} [DecidableEq α] {n : ℕ}

def fit (x y : Rule α) (R : Finset α) :=
  ∃ A B, x.W A ∧ y.W B ∧ Disjoint A B ∧ A ⊆ R ∧ B ⊆ R

lemma fit_split {x y : Rule α} (ne : x.W ≠ y.W) (U V : Finset α)
    (hu : x.C ⊆ U) (hv : x.C ⊆ V) (cover : y.C ⊆ U ∪ V) :
    fit x y y.C ∨ fit x y U ∨ fit x y V := by
  obtain ⟨S,a,b⟩ := pair x y ne
  by_cases h : x.W (y.C ∩ S)
  · exact Or.inl ⟨_,_,h,b,(off _ _).symm.mono_left inter_subset_right,
      inter_subset_left,sdiff_subset⟩
  right
  by_cases c : y.W ((y.C ∩ U) \ (x.C ∩ S))
  · exact Or.inl ⟨_,_,(mms_self_dual_local x.dual _).mpr a,c,(off _ _).symm,
      inter_subset_left.trans hu,sdiff_subset.trans inter_subset_right⟩
  right
  have g := rest y c
  refine ⟨_,_,rest x h,g,?_,sdiff_subset.trans hv,?_⟩
  · apply disjoint_left.mpr
    intro v vv vw
    obtain ⟨mx,ns⟩ := mem_sdiff.mp vv
    obtain ⟨my,t⟩ := mem_sdiff.mp vw
    exact t (mem_sdiff.mpr ⟨mem_inter.mpr ⟨my,hu mx⟩,
      fun e => ns (mem_inter.mpr ⟨my,(mem_inter.mp e).2⟩)⟩)
  · intro v vv
    obtain ⟨my,t⟩ := mem_sdiff.mp vv
    rcases mem_union.mp (cover my) with l|r
    · by_contra e
      exact t (mem_sdiff.mpr ⟨mem_inter.mpr ⟨my,l⟩,fun u => e (hv (mem_inter.mp u).1)⟩)
    exact r

abbrev Marks (n : ℕ) := Fin n → Bool

def flipSet (f : Fin n → Prop) [DecidablePred f] : Marks n ≃ Marks n :=
  let t : Marks n → Marks n := fun b i => if f i then !(b i) else b i
  have inv : Function.Involutive t := by
    intro b
    funext i
    by_cases h : f i <;> simp [t,h]
  ⟨t,t,inv,inv⟩

def switch (i : Fin n) : Marks n ≃ Marks n := flipSet fun j => j ≠ i
def reverseAll (n : ℕ) : Marks n ≃ Marks n := flipSet fun _ => True

def area (X Y : Row α n) (b : Marks n) (i : Fin n) : Finset α :=
  if b i then (X.atL i).C ∪ ((Y.atL i).C \
    (univ.filter fun j => b j = true).biUnion (fun j => (X.atL j).C))
  else ∅

lemma area_dis (X Y : Row α n) (b : Marks n) :
    Pairwise fun i j => Disjoint (area X Y b i) (area X Y b j) := by
  intro i j ne
  by_cases hi : b i = true
  case neg => simp [area,hi]
  by_cases hj : b j = true
  case neg => simp [area,hj]
  simp only [area,hi,hj,if_true]
  rw [disjoint_union_left,disjoint_union_right,disjoint_union_right]
  refine ⟨⟨X.sep _ _ ne,?_⟩,⟨?_,(Y.sep _ _ ne).mono sdiff_subset sdiff_subset⟩⟩
  · apply (off _ _).symm.mono_left
    exact fun _ h => mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩
  · apply (off _ _).mono_right
    exact fun _ h => mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩,h⟩

lemma area_choice (X Y : Row α n) (i : Fin n) (ne : (X.atL i).W ≠ (Y.atL i).W)
    (b : Marks n) (hi : b i = true) :
    fit (X.atL i) (Y.atL i) (Y.atL i).C ∨
    fit (X.atL i) (Y.atL i) (area X Y b i) ∨
    fit (X.atL i) (Y.atL i) (area X Y (switch i b) i) := by
  have hs : switch i b i = true := by simp [switch,flipSet,hi]
  apply fit_split ne
  · unfold area
    rw [if_pos hi]
    exact subset_union_left
  · unfold area
    rw [if_pos hs]
    exact subset_union_left
  simp only [area,hi,hs,if_true]
  intro v hv
  by_contra hh
  simp only [mem_union,mem_sdiff,mem_biUnion,mem_filter,mem_univ,true_and,hv,not_or,
    not_not] at hh
  obtain ⟨⟨hx,k,bk,ak⟩,_,l,bl,al⟩ := hh
  have e : k = l := Classical.byContradiction fun no => disjoint_left.mp (X.sep _ _ no) ak al
  subst l
  have fk : k ≠ i := fun u => hx (u ▸ ak)
  simp [switch,flipSet,fk,bk] at bl

lemma mark_count {L : ℕ} (S : Finset (Triple n)) (ok : Marks n → Fin n → Prop)
    (exactY : Fin n → Prop)
    (hyp : ∀ p ∈ S, ∀ b : Marks n, b p.2.2 = true →
      exactY p.2.2 ∨ ok b p.2.2 ∨ ok (switch p.2.2 b) p.2.2)
    (limit : ∀ b, (S.filter fun p => ok b p.2.2).card ≤ L)
    (limY : (S.filter fun p => exactY p.2.2).card ≤ L) :
    S.card ≤ 5*L := by
  let f (b : Marks n) (p : Triple n) : ℕ := if ok b p.2.2 then 1 else 0
  let g (p : Triple n) : ℕ := if exactY p.2.2 then 1 else 0
  let m := Fintype.card (Marks n)
  have mp : 0 < m := Fintype.card_pos
  have count (p) (hp : p ∈ S) : m ≤ m * g p + 4 * ∑ b, f b p := by
    let h (b : Marks n) := f b p + f (switch p.2.2 b) p
    have eq : ∑ b, h b = 2 * ∑ b, f b p := by
      unfold h
      rw [sum_add_distrib,Equiv.sum_comp (switch p.2.2) (fun b => f b p),two_mul]
    have each (b : Marks n) (hb : b p.2.2 = true) : 1 ≤ g p + h b := by
      rcases hyp p hp b hb with a|a|a
      · simp [g,a]
      · simp [h,f,a]
        omega
      simp [h,f,a]
      omega
    have pt (b : Marks n) : 1 ≤ g p + (h b + h (reverseAll n b)) := by
      by_cases w : b p.2.2 = true
      · have := each b w
        omega
      have := each (reverseAll n b) (by simp [reverseAll,flipSet,w])
      omega
    have a := sum_le_sum (s:=univ) fun b _ => pt b
    rw [sum_const,sum_add_distrib,sum_const,sum_add_distrib,Equiv.sum_comp (reverseAll n) h,
      eq,smul_eq_mul,smul_eq_mul,card_univ,mul_one] at a
    unfold m
    omega
  have q := sum_le_sum (s:=S) count
  rw [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum,
    sum_comm (s:=S) (t:=univ)] at q
  have bl : ∑ p ∈ S, g p ≤ L := by simpa [g,←sum_filter] using limY
  have al : (∑ b, ∑ p ∈ S, f b p) ≤ m * (L) := by
    have u (b : Marks n) : (∑ p ∈ S, f b p) ≤ L := by
      simpa [f,←sum_filter] using limit b
    simpa [m,smul_eq_mul] using sum_le_sum (s:=univ) fun b _ => u b
  apply Nat.le_of_mul_le_mul_right _ mp
  exact q.trans ((Nat.add_le_add (Nat.mul_le_mul_left m bl)
    (Nat.mul_le_mul_left 4 al)).trans_eq (by ring))

end
end MmsTrio

open Finset

theorem mms_matched_four_failure_bound {α : Type} [DecidableEq α] (n : ℕ)
    (C D X Y : Fin n → Finset α)
    (U V W Z : Fin n → Finset α → Prop)
    (d : Pairwise fun j k => Disjoint (D j) (D k))
    (dx : Pairwise fun j k => Disjoint (X j) (X k))
    (dy : Pairwise fun j k => Disjoint (Y j) (Y k))
    (hu : ∀ i, mms_self_dual (C i) (U i))
    (hv : ∀ i, mms_self_dual (D i) (V i))
    (hw : ∀ i, mms_self_dual (X i) (W i))
    (hz : ∀ i, mms_self_dual (Y i) (Z i))
    (E : Finset (Fin n × Fin n × Fin n))
    (bad : ∀ p ∈ E, W p.2.2 ≠ Z p.2.2 ∧ ¬∃ A B L M,
      U p.1 A ∧ V p.2.1 B ∧ W p.2.2 L ∧ Z p.2.2 M ∧
      Disjoint A B ∧ Disjoint A L ∧ Disjoint A M ∧ Disjoint B L ∧ Disjoint B M ∧ Disjoint L M) :
    E.card ≤ 30*n^2 := by
  classical
  let xx := MmsTrio.make n X W dx hw
  let yy := MmsTrio.make n Y Z dy hz
  let ok (R : Fin n → Finset α) (i : Fin n) :=
    MmsTrio.fit (xx.atL i) (yy.atL i) (R i)
  have limit (R : Fin n → Finset α) (rd : Pairwise fun i j => Disjoint (R i) (R j)) :
      (E.filter fun p => ok R p.2.2).card ≤ 6*n^2 := by
    apply mms_two_wins_common_deletion_bound n C D R U V d rd hu hv
    intro p hp
    obtain ⟨e,L,M,l,m,dis,sl,sm⟩ := mem_filter.mp hp
    rintro ⟨A,B,a,b,ab,ar,br⟩
    exact (bad _ e).2 ⟨A,B,L,M,a,b,l,m,ab,ar.mono_right sl,ar.mono_right sm,
      br.mono_right sl,br.mono_right sm,dis⟩
  rw [show 30*n^2 = 5*(6*n^2) by ring]
  exact MmsTrio.mark_count E (fun b => ok (MmsTrio.area xx yy b)) (ok Y)
    (fun p hp b hb => MmsTrio.area_choice xx yy _ (bad p hp).1 b hb)
    (fun b => limit _ (MmsTrio.area_dis xx yy b)) (limit Y dy)
