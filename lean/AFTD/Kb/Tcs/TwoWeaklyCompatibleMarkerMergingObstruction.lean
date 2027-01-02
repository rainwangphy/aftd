import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction

/-!
# two_weakly_compatible_marker_merging_obstruction

Topic: combinatorics   Node: 39c305d4f761

Provenance: helper lemma. OP-3554. IN-3552 experiments 101432, 101435, 101438 on compressing the outside points of a fan. The finite compatibility check adapts SplitTen.works from two_weakly_compatible_ten_double_deletion_obstruction.

On labels 0 through 10 consider the sides 013, 234, 012345, 136, 012346, 012356, 017, 138, 039, 023, with strings denoting sets of single digits. These form a 2-weakly compatible system. At least three one-element deletions of the set 0123456 are represented, allowing either shore. No set of size at most six has more than two represented one-element deletions. Keep the first seven labels and replace the final labels of 017, 138 and 039 independently by 7 or 8. Every resulting system on labels 0 through 8 violates 2-weak compatibility.
-/

namespace SplitMerge
open SplitRun

def raw : List ℕ := [11,28,63,74,95,111,131,266,521,13]

def side (t : ℕ) : Finset (Fin 11) := Finset.univ.filter (fun x => t.testBit x.val)
def fam := raw.toFinset.image side

lemma member {x : Fin 11} {t : ℕ} : x ∈ side t ↔ t.testBit x.val = true := by simp [side]

def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces L))

end SplitMerge

namespace SplitMerge
set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 11).sublistsLen 6).all ok = true := by decide +kernel
end SplitMerge

namespace SplitMerge
open SplitRun

lemma absent (L : List ℕ) (hL : L ∈ (List.range 11).sublistsLen 6) (p q : ℕ)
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

lemma collect (T : Finset (Fin 11)) (ht : T.card = 6) :
    ∃ L : List ℕ, L ∈ (List.range 11).sublistsLen 6 ∧ L.length = 6 ∧ L.Nodup ∧
      (∀ x ∈ T, (x:Fin 11).val ∈ L) ∧ (∀ i ∈ L, ∃ x ∈ T, (x:Fin 11).val = i) := by
  let Z := T.image Fin.val
  let L := (List.range 11).filter (fun x => decide (x ∈ Z))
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

end SplitMerge

namespace SplitMerge
open Finset


def table (n a b c : ℕ) : Finset (Finset (Fin n)) :=
  ([11,28,63,74,95,111,3+2^a,10+2^b,9+2^c,13] : List ℕ).toFinset.image
    (fun t => univ.filter (fun x : Fin n => t.testBit x.val))

def sides (S : Finset (Finset (Fin 11))) :=
  S ∪ S.image (fun W => Wᶜ)

def drops (S : Finset (Finset (Fin 11))) (D : Finset (Fin 11)) :=
  D.filter (fun x => D.erase x ∈ sides S)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
lemma cap : ∀ U ∈ sides fam, ∀ V ∈ sides fam, (U ∪ V).card ≤ 6 →
    (drops fam (U ∪ V)).card ≤ 2 := by decide +kernel

lemma small (D : Finset (Fin 11)) (h : D.card ≤ 6) : (drops fam D).card ≤ 2 := by
  by_contra! bad
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp
    (show 1 < (drops fam D).card by omega)
  obtain ⟨dx,ex⟩ := mem_filter.mp hx
  obtain ⟨dy,ey⟩ := mem_filter.mp hy
  have eq : D.erase x ∪ D.erase y = D := by
    ext z
    simp only [mem_union,mem_erase]
    by_cases zx : z = x
    · simp [zx,xy]
    simp [zx]
  have t := cap _ ex _ ey
  rw [eq] at t
  exact bad.not_ge (t h)

def witness (a b c : ℕ) : Fin 9 × Fin 9 × Finset (Fin 9) :=
  if b = c then (2,4,{0,1,3,Fin.ofNat 9 b})
  else if a = b then (1,Fin.ofNat 9 a,{0,2,3,Fin.ofNat 9 c})
  else (0,Fin.ofNat 9 a,{1,3,6,Fin.ofNat 9 b})

set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
lemma bad_check : ∀ a b c : Fin 2,
    let S := table 9 (7+a.val) (7+b.val) (7+c.val)
    let z := witness (7+a.val) (7+b.val) (7+c.val)
    let p := z.1
    let q := z.2.1
    let A := z.2.2
    p ≠ q ∧ p ∉ A ∧ q ∉ A ∧ A.card = 4 ∧ ∀ x ∈ A, ∃ B ∈ S,
      (p ∈ B ↔ q ∈ B) ∧ (∀ y ∈ A, ((y ∈ B ↔ p ∈ B) ↔ y = x)) := by
  decide +kernel

lemma bad (a b c : Fin 2) :
    ¬ split_sides_two_weakly_compatible (table 9 (7+a.val) (7+b.val) (7+c.val)) := by
  intro ok
  apply ok
  let z := witness (7+a.val) (7+b.val) (7+c.val)
  exact ⟨z.1,z.2.1,z.2.2,bad_check a b c⟩

end SplitMerge

theorem two_weakly_compatible_marker_merging_obstruction :
    let S := SplitMerge.table 11 7 8 9
    split_sides_two_weakly_compatible S ∧
    (SplitMerge.drops S {0,1,2,3,4,5,6}).card ≥ 3 ∧
    (∀ D : Finset (Fin 11), D.card ≤ 6 → (SplitMerge.drops S D).card ≤ 2) ∧
    (∀ a b c : Fin 2, ¬ split_sides_two_weakly_compatible
      (SplitMerge.table 9 (7+a.val) (7+b.val) (7+c.val))) := by
  have eq : SplitMerge.table 11 7 8 9 = SplitMerge.fam := by decide +kernel
  dsimp only
  rw [eq]
  exact ⟨SplitMerge.works,by decide +kernel,SplitMerge.small,SplitMerge.bad⟩
