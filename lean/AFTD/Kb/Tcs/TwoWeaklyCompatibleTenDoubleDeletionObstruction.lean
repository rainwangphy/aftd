import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# two_weakly_compatible_ten_double_deletion_obstruction

Topic: combinatorics   Node: 43ae4bf4df0c

Provenance: original. Related work: OP-3554 after arXiv:2612.01710 §6, using restriction of unordered splits as in arXiv:2608.23275 §2. The obstruction of AFTD experiment 67504 led to the pair separation and two-deletion variants tested in 67560–67562.

There exists a family S of exactly 103 subsets of Fin 10, each omitting 0, satisfying split_sides_two_weakly_compatible. For any surviving label r, orient each side by taking its complement if it contains r, and erase the deleted labels. Counting distinct images, deleting any one x leaves exactly 80 when x=0, exactly 78 when x is 2 or 7, and exactly 79 otherwise. For all x<y deleting both leaves at most 59 for every surviving r. Also for all x<y at least 14 members A of S have size from 3 through 7 and satisfy at least one of the following conditions. Exactly one of x,y belongs to A, or A has size 3 and contains both, or A has size 7 and contains neither.
-/

namespace SplitTen
open SplitRun

def raw : List ℕ :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 32, 34, 36, 40, 48, 64, 66, 68, 70, 72, 74, 78, 80, 82, 86, 96, 128, 130, 132, 136, 144, 160, 164, 192, 256, 258, 260, 264, 268, 270, 272, 288, 292, 300, 302, 320, 334, 366, 384, 392, 416, 420, 424, 510, 512, 514, 516, 520, 528, 532, 534, 544, 548, 564, 566, 576, 598, 630, 640, 656, 672, 688, 766, 768, 800, 804, 812, 814, 820, 822, 830, 878, 886, 894, 928, 932, 936, 940, 942, 944, 948, 950, 958, 990, 1006, 1014, 1018, 1020, 1022]

def side (t : ℕ) : Finset (Fin 10) := Finset.univ.filter (fun x => t.testBit x.val)
def fam := raw.toFinset.image side

lemma member {x : Fin 10} {t : ℕ} : x ∈ side t ↔ t.testBit x.val = true := by simp [side]

def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces L))

def normalize (x r : Fin 10) (B : Finset (Fin 10)) : Finset (Fin 10) :=
  (if r ∈ B then Bᶜ else B).erase x

def reference (x : Fin 10) : Fin 10 := if x = 0 then 1 else 0

end SplitTen

namespace SplitTen
set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 10).sublistsLen 6).all ok = true := by decide +kernel
end SplitTen

namespace SplitTen
open SplitRun

lemma absent (L : List ℕ) (hL : L ∈ (List.range 10).sublistsLen 6) (p q : ℕ)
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

end SplitTen

namespace SplitTen
open Finset

lemma size : fam.card = 103 := by decide +kernel
lemma normed : ∀ B ∈ fam, (0 : Fin 10) ∉ B := by decide +kernel

set_option maxHeartbeats 3200000 in
lemma oneCount : ∀ x : Fin 10, (fam.image (normalize x (reference x))).card =
    if x = 0 then 80 else if x = 2 ∨ x = 7 then 78 else 79 := by decide +kernel

def main (x y : Fin 10) (A : Finset (Fin 10)) : Prop :=
  3 ≤ A.card ∧ A.card ≤ 7 ∧
    (¬ (x ∈ A ↔ y ∈ A) ∨ (A.card = 3 ∧ x ∈ A ∧ y ∈ A) ∨ (A.card = 7 ∧ x ∉ A ∧ y ∉ A))

instance (x y : Fin 10) (A : Finset (Fin 10)) : Decidable (main x y A) := by
  unfold main
  infer_instance

set_option maxHeartbeats 3000000 in
lemma pairCount : ∀ x y : Fin 10, x < y → 14 ≤ (fam.filter (main x y)).card := by decide +kernel

def anchor (x y : Fin 10) : Fin 10 :=
  if x = 0 then if y = 1 then 2 else 1 else 0

def eraseBits (x y : Fin 10) (t : ℕ) : ℕ :=
  (if t.testBit (anchor x y).val then t ^^^ 1023 else t) &&&
    ((1023 ^^^ 2^x.val) ^^^ 2^y.val)

set_option maxHeartbeats 3400000 in
lemma upper : ∀ x y : Fin 10, x < y → (raw.toFinset.image (eraseBits x y)).card ≤ 59 :=
  by decide +kernel

end SplitTen

namespace SplitTen
open Finset

def twice (x y r : Fin 10) (A : Finset (Fin 10)) := (normalize x r A).erase y

lemma two_image (x y : Fin 10) (h : x < y) (t : ℕ) :
    side (eraseBits x y t) = twice x y (anchor x y) (side t) := by
  ext i
  have full : Nat.testBit 1023 i.val = true := by fin_cases i <;> decide
  by_cases hi : i = x
  · subst i
    simp [member,eraseBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,full,
      Fin.val_inj,h.ne.symm,twice,normalize]
  by_cases hj : i = y
  · subst i
    simp [member,eraseBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,full,
      Fin.val_inj,Ne.symm hi,twice,normalize]
  by_cases he : t.testBit (anchor x y).val = true <;>
    simp [eraseBits,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow,full,Fin.val_inj,
      Ne.symm hi,Ne.symm hj,hi,hj,twice,normalize,member,he]

lemma double_bound (x y r : Fin 10) (h : x < y) (rx : r ≠ x) (ry : r ≠ y) :
    (fam.image (twice x y r)).card ≤ 59 := by
  have q : (fam.image (twice x y (anchor x y))).card ≤ 59 := by
    have z : fam.image (twice x y (anchor x y)) =
        (raw.toFinset.image (eraseBits x y)).image side := by
      rw [fam,image_image,image_image]
      simp only [Function.comp_def,two_image x y h]
    rw [z]
    exact card_image_le.trans (upper x y h)
  have k (B : Finset (Fin 10)) :
      twice x y r (twice x y (anchor x y) B) = twice x y r B := by
    ext i
    by_cases ix : i = x
    · simp [twice,normalize,ix]
    by_cases iy : i = y
    · simp [twice,normalize,iy]
    by_cases e : anchor x y ∈ B <;> by_cases f : r ∈ B <;>
      simp [twice,normalize,ix,iy,rx,ry,e,f]
  have e : (fam.image (twice x y (anchor x y))).image (twice x y r) =
      fam.image (twice x y r) := by
    rw [image_image]
    simp only [Function.comp_def,k]
  rw [← e]
  exact card_image_le.trans q
end SplitTen

namespace SplitTen

lemma again (x r s : Fin 10) (sx : s ≠ x) (B : Finset (Fin 10)) :
    normalize x s (normalize x r B) = normalize x s B := by
  ext i
  by_cases e : i = x
  · simp [normalize,e]
  by_cases h : r ∈ B <;> by_cases k : s ∈ B <;>
    simp [normalize,h,k,sx,e]

lemma le (x r s : Fin 10) (sx : s ≠ x) :
    (fam.image (normalize x s)).card ≤ (fam.image (normalize x r)).card := by
  have eq : (fam.image (normalize x r)).image (normalize x s) = fam.image (normalize x s) := by
    rw [Finset.image_image]
    simp only [Function.comp_def,again x r s sx]
  rw [← eq]
  exact Finset.card_image_le

lemma ref_ne (x : Fin 10) : reference x ≠ x := by
  unfold reference
  split
  · subst x; decide
  · exact Ne.symm (by assumption)

lemma all_drops (x r : Fin 10) (hr : r ≠ x) :
    (fam.image (normalize x r)).card = if x = 0 then 80 else if x = 2 ∨ x = 7 then 78 else 79 := by
  rw [← oneCount x]
  exact le_antisymm (le x _ r hr) (le x _ _ (ref_ne x))

end SplitTen

theorem two_weakly_compatible_ten_double_deletion_obstruction :
    ∃ S : Finset (Finset (Fin 10)), S.card = 103 ∧ (∀ B ∈ S, (0 : Fin 10) ∉ B) ∧
      split_sides_two_weakly_compatible S ∧
      (∀ x r : Fin 10, r ≠ x →
        (S.image (fun B => (if r ∈ B then Bᶜ else B).erase x)).card =
          if x = 0 then 80 else if x = 2 ∨ x = 7 then 78 else 79) ∧
      (∀ x y r : Fin 10, x < y → r ≠ x → r ≠ y →
        (S.image (fun B => ((if r ∈ B then Bᶜ else B).erase x).erase y)).card ≤ 59) ∧
      (∀ x y : Fin 10, x < y →
        14 ≤ (S.filter (fun A => 3 ≤ A.card ∧ A.card ≤ 7 ∧
          (¬ (x ∈ A ↔ y ∈ A) ∨ (A.card = 3 ∧ x ∈ A ∧ y ∈ A) ∨
            (A.card = 7 ∧ x ∉ A ∧ y ∉ A)))).card) := by
  exact ⟨SplitTen.fam,SplitTen.size,SplitTen.normed,SplitTen.works,SplitTen.all_drops,
    SplitTen.double_bound,SplitTen.pairCount⟩
