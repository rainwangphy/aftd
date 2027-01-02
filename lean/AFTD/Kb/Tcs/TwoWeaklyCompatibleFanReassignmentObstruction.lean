import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction

/-!
# two_weakly_compatible_fan_reassignment_obstruction

Topic: combinatorics   Node: b523dcdb353b

Provenance: helper lemma. OP-3554. IN-3552 experiments 101783, 101785, 101787, 101791 and 101792 on changing the outside points of every short core in a three-drop fan. The finite compatibility check adapts SplitTen.works.

On labels 0 through 10 take the eight subsets encoded by bit masks 63,95,111,521,140,1096,266,1048, with label i represented by bit i. This family is 2-weakly compatible. Allowing both shores, at least three deletions of a single label from {0,1,2,3,4,5,6} occur and every set with at most six labels admits at most two such deletions. Keep the first three masks fixed. Replace the remaining five by the five pairs encoded by 9,10,12,24,72, each independently augmented by a nonempty subset of {7,8}. All 243 resulting families on nine labels violate 2-weak compatibility.
-/

namespace SplitReassign
open SplitRun

def raw : List ℕ := [63,95,111,521,140,1096,266,1048]

def side (t : ℕ) : Finset (Fin 11) := Finset.univ.filter (fun x => t.testBit x.val)
def fam := raw.toFinset.image side

lemma member {x : Fin 11} {t : ℕ} : x ∈ side t ↔ t.testBit x.val = true := by simp [side]

def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)

def ok (L : List ℕ) := check (bits (traces L))

end SplitReassign

namespace SplitReassign
set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 11).sublistsLen 6).all ok = true := by decide +kernel
end SplitReassign

namespace SplitReassign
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

end SplitReassign

namespace SplitReassign
open Finset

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

def imageRows (x y z u v : Fin 3) : Finset (Finset (Fin 9)) :=
  ([63,95,111,9+128*(x.val+1),10+128*(y.val+1),12+128*(z.val+1),
    24+128*(u.val+1),72+128*(v.val+1)] : List ℕ).toFinset.image
    (fun t => univ.filter (fun i : Fin 9 => t.testBit i.val))

def clashAt (j a b : Fin 9) (u v : Fin 3) : Fin 9 × Fin 9 × Finset (Fin 9) :=
  let k := if j = 7 then (8 : Fin 9) else 7
  if 7+u.val = k.val then (4,k,{j,a,b,3})
  else if 7+v.val = k.val then (6,k,{j,a,b,3})
  else (3,j,{a,b,4,6})

def witness (x y z u v : Fin 3) : Fin 9 × Fin 9 × Finset (Fin 9) :=
  if x = 2 then (7,8,{4,5,6,0})
  else if y = 2 then (7,8,{4,5,6,1})
  else if z = 2 then (7,8,{4,5,6,2})
  else if x = y then clashAt (Fin.ofNat 9 (7+x.val)) 0 1 u v
  else if x = z then clashAt (Fin.ofNat 9 (7+x.val)) 0 2 u v
  else clashAt (Fin.ofNat 9 (7+y.val)) 1 2 u v

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
lemma certificate : ∀ x y z u v : Fin 3,
    let R := imageRows x y z u v
    let j := witness x y z u v
    let p := j.1
    let q := j.2.1
    let W := j.2.2
    p ≠ q ∧ p ∉ W ∧ q ∉ W ∧ W.card = 4 ∧ ∀ i ∈ W, ∃ B ∈ R,
      (p ∈ B ↔ q ∈ B) ∧ (∀ l ∈ W, ((l ∈ B ↔ p ∈ B) ↔ l = i)) := by
  decide +kernel

end SplitReassign

theorem two_weakly_compatible_fan_reassignment_obstruction :
    let S := SplitReassign.fam
    split_sides_two_weakly_compatible S ∧
    (SplitReassign.drops S {0,1,2,3,4,5,6}).card ≥ 3 ∧
    (∀ D : Finset (Fin 11), D.card ≤ 6 → (SplitReassign.drops S D).card ≤ 2) ∧
    (∀ x y z u v : Fin 3, ¬ split_sides_two_weakly_compatible
      (SplitReassign.imageRows x y z u v)) := by
  refine ⟨SplitReassign.works,by decide +kernel,SplitReassign.small,?_⟩
  intro x y z u v good
  apply good
  let j := SplitReassign.witness x y z u v
  exact ⟨j.1,j.2.1,j.2.2,SplitReassign.certificate x y z u v⟩
