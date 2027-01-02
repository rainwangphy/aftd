import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSharpFanUpperBound
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_nonminimal_thin_obstruction

Topic: combinatorics   Node: 0d4e16a36727

Provenance: helper lemma. OP-3554. IN-3552 on minimal fans and loss at a residual label, using the forbidden pattern from arXiv:2612.01710, section 2. Experiment 101518. The compatibility check adapts the method of SplitTen.works.

In a 2-weakly compatible split system let A be a set of at least four labels, P three tags outside A and k ≥ 3 the number of other labels. Suppose each side consisting of A plus one tag occurs and all splits with a side of size at most two are represented. Record each nonperipheral split by its side having at most one tag. Call this side thin if it has at most one element of A or contains A and a tag. For |A| = 4 and k = 3 there is such a system with more than k²+4k+2 thin sides.
-/

namespace SplitSmallTen
open SplitRun

variable (raw : List ℕ)

def side (t : ℕ) : Finset (Fin 10) := Finset.univ.filter (fun x => t.testBit x.val)
def fam := raw.toFinset.image side

lemma member {x : Fin 10} {t : ℕ} : x ∈ side t ↔ t.testBit x.val = true := by simp [side]

def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces raw L))

variable (cert : ((List.range 10).sublistsLen 6).all (ok raw) = true)
include cert in
lemma absent (L : List ℕ) (hL : L ∈ (List.range 10).sublistsLen 6) (p q : ℕ)
    (hp : p < 6) (hq : q < 6) (hpq : p ≠ q) :
    ∃ k : ℕ, k < 6 ∧ k ≠ p ∧ k ≠ q ∧ ∀ v, target p q k v ∉ traces raw L := by
  have h := List.all_eq_true.mp cert L hL
  unfold ok check at h
  have z := List.all_eq_true.mp (List.all_eq_true.mp h p (List.mem_range.mpr hp)) q
    (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, beq_iff_eq, hpq, false_or, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at z
  obtain ⟨k,hk,⟨⟨a,b⟩,c⟩,d⟩ := z
  refine ⟨k,hk,a,b,?_⟩
  intro v hv
  have e := include_bit hv
  cases v
  · simp [c] at e
  · simp [d] at e

lemma collect (T : Finset (Fin 10)) (ht : T.card = 6) :
    ∃ L : List ℕ, L ∈ (List.range 10).sublistsLen 6 ∧ L.length = 6 ∧ L.Nodup ∧
      (∀ x ∈ T, (x:Fin 10).val ∈ L) ∧ (∀ i ∈ L, ∃ x ∈ T, (x:Fin 10).val = i) := by
  let Z := T.image Fin.val
  let L := (List.range 10).filter (fun x => decide (x ∈ Z))
  have h : ∀ i, i ∈ L ↔ i ∈ Z := by
    intro i
    simp only [L,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
    rintro hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact x.isLt
  have d : L.Nodup := List.nodup_range.filter _
  have e : L.toFinset = Z := by ext; simp only [List.mem_toFinset,h]
  have len : L.length = 6 := by
    rw [← List.toFinset_card_of_nodup d,e]
    exact (Finset.card_image_of_injective T Fin.val_injective).trans ht
  refine ⟨L,List.mem_sublistsLen.mpr ⟨List.filter_sublist,len⟩,len,d,?_,?_⟩
  · intro x hx
    exact (h x.val).mpr (Finset.mem_image_of_mem _ hx)
  · exact fun i hi => Finset.mem_image.mp ((h i).mp hi)

include cert in
lemma works : split_sides_two_weakly_compatible (fam raw) := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,hL,len,hd,ft,tf⟩ := collect T hc
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (ft p (by simp [T]))
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (ft q (by simp [T]))
  have ij : i ≠ j := by
    rintro rfl
    exact hpq (Fin.ext (ei.symm.trans ej))
  obtain ⟨k,hk,ki,kj,miss⟩ := absent raw cert L hL i j (len ▸ hi) (len ▸ hj) ij
  have hk' : k < L.length := by omega
  obtain ⟨a,hat,ek⟩ := tf _ (List.getElem_mem hk')
  have he : a ∈ A := by
    simp only [T,Finset.mem_insert] at hat
    rcases hat with rfl | rfl | ha'
    · exact (ki ((List.getElem_inj hd).mp (ek.symm.trans ei.symm))).elim
    · exact (kj ((List.getElem_inj hd).mp (ek.symm.trans ej.symm))).elim
    · exact ha'
  obtain ⟨B,hB,hsame,hb⟩ := h a he
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hB
  have hex : L.map (t.testBit) = target i j k (t.testBit p.val) := by
    apply realize tf hd len hi hj hk' ei ej ek.symm
    intro x hx
    rw [Bool.eq_iff_iff,← member (x := x),← member (x := p)]
    simp only [T,Finset.mem_insert] at hx
    rcases hx with rfl|rfl|hx
    · simp
    · simp [hsame]
    · have hxp : x ≠ p := fun e => hp (e ▸ hx)
      have hxq : x ≠ q := fun e => hq (e ▸ hx)
      simp only [hxp,hxq,false_or,hb x hx]
  apply miss (t.testBit p.val)
  rw [← hex]
  exact List.mem_map.mpr ⟨t,List.mem_toFinset.mp ht,rfl⟩

end SplitSmallTen

namespace SplitBare
set_option maxRecDepth 14000
open Finset SplitSmallTen

def raw : List ℕ := [7,11,15,22,23,35,37,39,76,79,148,150,151,292,293,295,55,51,47,43,41,31,27,26]
def fam := SplitSmallTen.fam raw

set_option maxHeartbeats 3000000 in
lemma works : split_sides_two_weakly_compatible fam :=
  SplitSmallTen.works raw (by decide +kernel)

open OP2807.Bridge SplitSharp

def A := side 960
def P := side 56
def pick (b : ℕ) := if (side b ∩ P).card ≤ 1 then side b else (side b)ᶜ

set_option maxHeartbeats 3000000 in
lemma tests : (raw.toFinset.image pick).card = 24 ∧
    (∀ b ∈ raw, (pick b ∩ P).card ≤ 1 ∧ 3 ≤ (pick b).card ∧ (pick b).card + 3 ≤ 10 ∧
    ((pick b ∩ A).card ≤ 1 ∨ ((pick b ∩ P).Nonempty ∧ A.card ≤ (pick b ∩ A).card))) := by
  decide +kernel

lemma fan : Fan fam A P := by
  unfold Fan Side
  decide +kernel

lemma lower {S : Finset (Finset (Fin 10))} (s : fam ⊆ S) :
    24 ≤ (thin S A P).card := by
  rw [← tests.1]
  apply card_le_card
  intro W hw
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  have u : Side S (side b) := Or.inl (s (mem_image_of_mem _ hb))
  have v : Side S (pick b) := by unfold pick; split <;> first | exact u | exact u.flip
  obtain ⟨tag,lo,hi,w⟩ := tests.2 b (List.mem_toFinset.mp hb)
  apply mem_thin.mpr
  refine ⟨⟨v,tag,lo,hi⟩,?_⟩
  rintro ⟨z,e⟩
  rcases w with w|⟨w,a⟩
  · omega
  exact (e w).not_ge a

end SplitBare

theorem two_weakly_compatible_nonminimal_thin_obstruction :
    ∃ (S : Finset (Finset (Fin 10))) (A P : Finset (Fin 10)),
      split_sides_two_weakly_compatible S ∧ OP2807.Bridge.Fan S A P ∧
      (∀ V : Finset (Fin 10), V.card ≤ 2 → OP2807.Bridge.Side S V) ∧
      A.card = 4 ∧ (A ∪ P)ᶜ.card = 3 ∧
      (A ∪ P)ᶜ.card^2 + 4 * (A ∪ P)ᶜ.card + 2 < (SplitSharp.thin S A P).card := by
  open SplitBare Finset in
    let T := univ.filter fun V : Finset (Fin 10) => V.card ≤ 2
    have sub : fam ⊆ fam ∪ T := subset_union_left
    have x : (A ∪ P)ᶜ.card = 3 := by decide +kernel
    refine ⟨fam ∪ T,A,P,two_weakly_compatible_union_peripheral fam T works
      (fun _ h => .inl (mem_filter.mp h).2),⟨fan.1,fan.2.1,?_⟩,?_,by decide +kernel,x,?_⟩
    · intro t ht
      rcases fan.2.2 t ht with a|a
      · exact .inl (sub a)
      exact .inr (sub a)
    · exact fun V v => .inl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v⟩))
    rw [x]
    exact lower sub
