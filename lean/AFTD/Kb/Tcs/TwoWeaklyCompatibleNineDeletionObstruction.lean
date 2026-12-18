import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.C

/-!
# two_weakly_compatible_nine_deletion_obstruction

Topic: combinatorics   Node: 0b102032227c

Provenance: original. Related work: OP-3554, the sharp-size follow-up of the AFTD quadratic bound on arXiv:2612.01710 §6. Tests the 3n−7 deletion route from the AFTD technique note 2026-12-13-op-2807-3, using the projection convention of arXiv:2608.23275 §2. Witness discovered in AFTD experiment 67504, reoriented and independently checked in 67515.

There exists a family S of exactly 80 subsets of Fin 9, all omitting 0, satisfying split_sides_two_weakly_compatible, with the following deletion counts. For every x in Fin 9 and every r different from x, form the image by taking the complement of each member containing r, leaving the other members unchanged, and then erasing x. This image has exactly 58 distinct members when x = 2 and 59 otherwise.
-/

namespace SplitNine
open SplitRun

def raw : List ℕ :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 32, 34, 36, 40, 48, 64, 66, 68, 70, 72, 74, 78, 80, 82, 86, 90, 94, 96, 128, 130, 132, 136, 144, 160, 164, 192, 200, 202, 208, 210, 218, 222, 254, 256, 258, 260, 264, 268, 270, 272, 288, 292, 300, 302, 320, 334, 350, 366, 382, 384, 392, 416, 420, 424, 446, 456, 458, 474, 478, 488, 490, 494, 502, 506, 508, 510]

def side (t : ℕ) : Finset (Fin 9) := Finset.univ.filter (fun x => t.testBit x.val)
def fam := raw.toFinset.image side

lemma member {x : Fin 9} {t : ℕ} : x ∈ side t ↔ t.testBit x.val = true := by simp [side]

def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces L))

def normalize (x r : Fin 9) (B : Finset (Fin 9)) : Finset (Fin 9) :=
  (if r ∈ B then Bᶜ else B).erase x

def reference (x : Fin 9) : Fin 9 := if x = 0 then 1 else 0

end SplitNine

namespace SplitNine
set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 9).sublistsLen 6).all ok = true := by decide +kernel
end SplitNine

namespace SplitNine
lemma size : fam.card = 80 := by decide +kernel
lemma normed : ∀ B ∈ fam, (0 : Fin 9) ∉ B := by decide +kernel

set_option maxHeartbeats 3000000 in
lemma drops : ∀ x : Fin 9, (fam.image (normalize x (reference x))).card =
    if x = 2 then 58 else 59 := by decide +kernel
end SplitNine

namespace SplitNine
open SplitRun

lemma absent (L : List ℕ) (hL : L ∈ (List.range 9).sublistsLen 6) (p q : ℕ)
    (hp : p < 6) (hq : q < 6) (hpq : p ≠ q) :
    ∃ k : ℕ, k < 6 ∧ k ≠ p ∧ k ≠ q ∧ ∀ v, target p q k v ∉ traces L := by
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

lemma collect (T : Finset (Fin 9)) (ht : T.card = 6) :
    ∃ L : List ℕ, L ∈ (List.range 9).sublistsLen 6 ∧ L.length = 6 ∧ L.Nodup ∧
      (∀ x ∈ T, (x:Fin 9).val ∈ L) ∧ (∀ i ∈ L, ∃ x ∈ T, (x:Fin 9).val = i) := by
  let Z := T.image Fin.val
  let L := (List.range 9).filter (fun x => decide (x ∈ Z))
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

lemma works : split_sides_two_weakly_compatible fam := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,hL,len,hd,ft,tf⟩ := collect T hc
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (ft p (by simp [T]))
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp (ft q (by simp [T]))
  have ij : i ≠ j := by
    rintro rfl
    exact hpq (Fin.ext (ei.symm.trans ej))
  obtain ⟨k,hk,ki,kj,miss⟩ := absent L hL i j (len ▸ hi) (len ▸ hj) ij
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

end SplitNine

namespace SplitNine

lemma again (x r s : Fin 9) (sx : s ≠ x) (B : Finset (Fin 9)) :
    normalize x s (normalize x r B) = normalize x s B := by
  ext i
  by_cases e : i = x
  · simp [normalize,e]
  by_cases h : r ∈ B <;> by_cases k : s ∈ B <;>
    simp [normalize,h,k,sx,e]

lemma le (x r s : Fin 9) (sx : s ≠ x) :
    (fam.image (normalize x s)).card ≤ (fam.image (normalize x r)).card := by
  have eq : (fam.image (normalize x r)).image (normalize x s) = fam.image (normalize x s) := by
    rw [Finset.image_image]
    simp only [Function.comp_def,again x r s sx]
  rw [← eq]
  exact Finset.card_image_le

lemma ref_ne (x : Fin 9) : reference x ≠ x := by
  unfold reference
  split
  · subst x; decide
  · exact Ne.symm (by assumption)

lemma all_drops (x r : Fin 9) (hr : r ≠ x) :
    (fam.image (normalize x r)).card = if x = 2 then 58 else 59 := by
  rw [← drops x]
  exact le_antisymm (le x _ r hr) (le x _ _ (ref_ne x))

end SplitNine

theorem two_weakly_compatible_nine_deletion_obstruction :
    ∃ S : Finset (Finset (Fin 9)), S.card = 80 ∧ (∀ B ∈ S, (0 : Fin 9) ∉ B) ∧
      split_sides_two_weakly_compatible S ∧ ∀ x r : Fin 9, r ≠ x →
        (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card =
          if x = 2 then 58 else 59 := by
  exact ⟨SplitNine.fam, SplitNine.size, SplitNine.normed, SplitNine.works, SplitNine.all_drops⟩
