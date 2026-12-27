import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.TwoWeaklyCompatibleNineDeletionObstruction
import AFTD.Kb.Tcs.SplitSidesRunCompatibility

/-!
# two_weakly_compatible_missing_cut_obstruction

Topic: combinatorics   Node: f6aa38d61ec4

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79590, 79592 and 79596. The example realizes the triangle loss bound and refutes a proposed induction using one of the labels at the missing cut. Reuses the SplitRun checker and SplitNine.collect.

On nine labels there is a 2-weakly compatible family S of 80 subsets omitting 8 whose full square bases for coordinates 0 and 1 are exactly the empty set and the prefixes of 2,3,4,5,6,7,8 of lengths 1,3,4,5,6. It contains {0,2,3}, {0,3,4} and {2,3,4}. Each of the two coordinates 3 and 4 kept together at the missing cut has a deletion derivative of size 21.
-/

namespace SplitGap
open SplitRun
def raw : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20, 22, 24, 25, 28, 29, 30, 31, 32, 33, 34, 36, 40, 41, 44, 45, 48, 56, 60, 61, 62, 63, 64, 65, 66, 68, 72, 80, 82, 86, 93, 94, 96, 112, 120, 124, 125, 126, 127, 128, 129, 130, 132, 136, 144, 160, 191, 192, 194, 210, 214, 222, 223, 224, 239, 240, 247, 248, 251, 252, 253, 254, 255]
def base := raw.toFinset.image SplitNine.side
def traces (L : List ℕ) := raw.map (fun t => L.map t.testBit)
def ok (L : List ℕ) := check (bits (traces L))
set_option maxHeartbeats 3000000 in
lemma cert : ((List.range 9).sublistsLen 6).all ok = true := by decide +kernel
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

lemma works : split_sides_two_weakly_compatible base := by
  rintro ⟨p,q,A,hpq,hp,hq,ha,h⟩
  let T := insert p (insert q A)
  have hc : T.card = 6 := by simp [T, hpq, hp, hq, ha]
  obtain ⟨L,hL,len,hd,ft,tf⟩ := SplitNine.collect T hc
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
    rw [Bool.eq_iff_iff,← SplitNine.member (x := x),← SplitNine.member (x := p)]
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

end SplitGap

theorem two_weakly_compatible_missing_cut_obstruction :
    ∃ S : Finset (Finset (Fin 9)),
      split_sides_two_weakly_compatible S ∧ (∀ B ∈ S, 8 ∉ B) ∧ S.card = 80 ∧
      SplitPuncture.face (SplitPuncture.face S 0) 1 =
        {∅,{2},{2,3,4},{2,3,4,5},{2,3,4,5,6},{2,3,4,5,6,7}} ∧
      {0,2,3} ∈ S ∧ {0,3,4} ∈ S ∧ {2,3,4} ∈ S ∧
      (SplitPuncture.face S 3).card = 21 ∧ (SplitPuncture.face S 4).card = 21 := by
  refine ⟨SplitGap.base,SplitGap.works,?_⟩
  decide +kernel
