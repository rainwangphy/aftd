import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenDoubleDeletionObstruction
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTenCompatibilityCertificate

/-!
# two_weakly_compatible_ten_regular_projections

Topic: combinatorics   Node: 3af7fea9f550

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79689, 79825 and 79828. Reuses SplitTen from the previous two-deletion obstruction, which had one deletion leaving 80 members. This family loses exactly 24 everywhere, ruling out even the one-step induction starting at ten labels. The counting convention includes the empty split.

The 103-side regular family is normalized and compatible, and erasing any one label using its designated reference leaves 79 splits.
-/

namespace SplitRegularTen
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

lemma works : split_sides_two_weakly_compatible fam := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,hL,len,hd,ft,tf⟩ := SplitTen.collect T hc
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
    rw [Bool.eq_iff_iff,← SplitTen.member (x := x),← SplitTen.member (x := p)]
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


open Finset
lemma size : fam.card = 103 := by decide +kernel
lemma normed : ∀ B ∈ fam, (0 : Fin 10) ∉ B := by decide +kernel

set_option maxHeartbeats 3200000 in
lemma oneCount : ∀ x : Fin 10, (fam.image (SplitTen.normalize x (SplitTen.reference x))).card =
    79 := by decide +kernel

end SplitRegularTen

theorem two_weakly_compatible_ten_regular_projections : SplitRegularTen.fam.card = 103 ∧
    (∀ A ∈ SplitRegularTen.fam, (0 : Fin 10) ∉ A) ∧
    split_sides_two_weakly_compatible SplitRegularTen.fam ∧
    ∀ x : Fin 10, (SplitRegularTen.fam.image (SplitTen.normalize x (SplitTen.reference x))).card = 79 := by
  exact ⟨SplitRegularTen.size,SplitRegularTen.normed,SplitRegularTen.works,SplitRegularTen.oneCount⟩
