import AFTD.Prelude
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# two_weakly_compatible_square_maximum

Topic: combinatorics   Node: a1f62c0d66d5

Provenance: original. Related work: OP-3554, arXiv:2612.01710 §6 and Appendix A, arXiv:2608.23275 §2. The AFTD technique note 2026-12-13-op-2807-3 proposed bounding the complete squares by puncturing the double derivative. Experiments 67448, 67468 and 67475 led to a proof with only two four-label exclusions.

For every natural n at least 7, for every 2-weakly compatible family S of subsets of Fin n and any three distinct labels x,y,r with r omitted by all members, the number of bases omitting x,y having all four lifts in S (the iterated SplitPuncture.face) is at most n−2. For every such n some family and three such distinct labels attain exactly n−2, with all members omitting r.
-/

namespace SplitFour
open Finset
variable {n : ℕ} {S : Finset (Finset (Fin n))}

def isolated (S : Finset (Finset (Fin n))) (a b c : Fin n) : Prop :=
  ∃ B ∈ S, ¬(a ∈ B ↔ b ∈ B) ∧ (b ∈ B ↔ c ∈ B)

lemma no_isolation {a b c : Fin n} (h : isolated S a b c)
    (v : ∀ B ∈ S, ∃ k : ℕ, (a ∈ B ↔ a.val < k) ∧
      (b ∈ B ↔ b.val < k) ∧ (c ∈ B ↔ c.val < k)) :
    (a.val < b.val ∧ a.val < c.val) ∨ (b.val < a.val ∧ c.val < a.val) := by
  obtain ⟨B,hB,i,j⟩ := h
  obtain ⟨k,x,y,z⟩ := v B hB
  rw [x,y] at i
  rw [y,z] at j
  omega

lemma line_compatible {X : Finset (Fin n)} (hx : X.card = 2)
    (hpref : ∀ B ∈ S, ∃ k : ℕ, ∀ i ∉ X, (i ∈ B ↔ (i:Fin n).val < k)) :
    split_sides_two_weakly_compatible S := by
  rintro ⟨p,q,A,hpq,hp,hq,hA,h⟩
  have s : 1 < (A \ X).card := by have := le_card_sdiff X A; omega
  obtain ⟨a,ah,b,bh,ab⟩ := one_lt_card.mp s
  obtain ⟨aa,ax⟩ := mem_sdiff.mp ah
  obtain ⟨ba,bx⟩ := mem_sdiff.mp bh
  let T := insert p (insert q A)
  have sz : T.card = 6 := by simp [T,hp,hq,hpq,hA]
  have sc : 0 < ((T \ X) \ {a,b}).card := by
    have := le_card_sdiff X T
    have := le_card_sdiff ({a,b} : Finset (Fin n)) (T \ X)
    rw [show ({a,b} : Finset (Fin n)).card = 2 by simp [ab]] at this
    omega
  obtain ⟨c,hc⟩ := card_pos.mp sc
  simp only [T,mem_sdiff,mem_insert,mem_singleton,not_or] at hc
  obtain ⟨⟨j,cx⟩,ca,cb⟩ := hc
  obtain ⟨D,hD,dp,dh⟩ := h a aa
  obtain ⟨E,hE,ep,eh⟩ := h b ba
  have da := (dh a aa).mpr rfl
  have eb := (eh b ba).mpr rfl
  have db := mt (dh b ba).mp ab.symm
  have ea := mt (eh a aa).mp ab
  have iso : isolated S a b c ∧ isolated S b a c ∧ isolated S c a b := by
    by_cases y : c ∈ A
    · obtain ⟨F,hF,fp,fh⟩ := h c y
      have fc := (fh c y).mpr rfl
      have fa := mt (fh a aa).mp (Ne.symm ca)
      have fb := mt (fh b ba).mp (Ne.symm cb)
      have dc := mt (dh c y).mp ca
      have ec := mt (eh c y).mp cb
      refine ⟨⟨D,hD,?_⟩,⟨E,hE,?_⟩,⟨F,hF,?_⟩⟩
      · clear * - da db dc; tauto
      · clear * - eb ea ec; tauto
      · clear * - fc fa fb; tauto
    · obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (A \ {a,b}).card by
        have := le_card_sdiff ({a,b} : Finset (Fin n)) A
        rw [show ({a,b} : Finset (Fin n)).card = 2 by simp [ab]] at this
        omega)
      simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hf
      obtain ⟨F,hF,fp,fh⟩ := h f hf.1
      have fa := mt (fh a aa).mp (Ne.symm hf.2.1)
      have fb := mt (fh b ba).mp (Ne.symm hf.2.2)
      have en (B : Finset (Fin n)) (v : p ∈ B ↔ q ∈ B) : c ∈ B ↔ p ∈ B := by
        rcases j with rfl|rfl|hc
        · rfl
        · exact v.symm
        · contradiction
      have dc := en D dp
      have ec := en E ep
      have fc := en F fp
      refine ⟨⟨E,hE,?_⟩,⟨D,hD,?_⟩,⟨F,hF,?_⟩⟩
      · clear * - eb ea ec; tauto
      · clear * - da db dc; tauto
      · clear * - fc fa fb; tauto
  have pos {u v w : Fin n} (hu : u ∉ X) (hv : v ∉ X) (hw : w ∉ X) (iv : isolated S u v w) :=
    no_isolation iv (by
      intro B hB
      obtain ⟨k,hk⟩ := hpref B hB
      exact ⟨k,hk u hu,hk v hv,hk w hw⟩)
  have i := pos ax bx cx iso.1
  have j := pos bx ax cx iso.2.1
  have k := pos cx ax bx iso.2.2
  omega
end SplitFour

namespace SplitFour
open Finset SplitPuncture

def front (n k : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < k

lemma family (n : ℕ) (hn : 7 ≤ n) :
    ∃ (S : Finset (Finset (Fin n))) (x y r : Fin n), x ≠ y ∧ r ≠ x ∧ r ≠ y ∧
      (∀ B ∈ S, r ∉ B) ∧ split_sides_two_weakly_compatible S ∧
      n - 2 ≤ (face (face S x) y).card := by
  let x : Fin n := ⟨n-1,by omega⟩
  let y : Fin n := ⟨n-2,by omega⟩
  let r : Fin n := ⟨n-3,by omega⟩
  have xy : x ≠ y := by simp [x,y]; omega
  have rx : r ≠ x := by simp [x,r]; omega
  have ry : r ≠ y := by simp [y,r]; omega
  let X : Finset (Fin n) := {x,y}
  let L := (range (n-2)).image (front n)
  let S := L.biUnion fun A => X.powerset.image fun C => A ∪ C
  refine ⟨S,x,y,r,xy,rx,ry,?_,?_,?_⟩
  · intro B hb
    obtain ⟨A,hA,hc⟩ := mem_biUnion.mp hb
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hA
    obtain ⟨C,hs,rfl⟩ := mem_image.mp hc
    have hcr : r ∉ C := fun h => (show r ∉ X by simp [X,rx,ry]) ((mem_powerset.mp hs) h)
    have := mem_range.mp hk
    rw [mem_union,or_iff_left hcr]
    simp [front,r]
    omega
  · apply line_compatible (X := X) (by simp [X,xy])
    intro B hb
    obtain ⟨A,hA,hc⟩ := mem_biUnion.mp hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hA
    obtain ⟨C,hs,rfl⟩ := mem_image.mp hc
    refine ⟨k,?_⟩
    intro i hi
    have hic := mt (show i ∈ C → i ∈ X from fun h => (mem_powerset.mp hs) h) hi
    simp [front,hic]
  · have uniq {a b : ℕ} (ha : a < n-2) (hb : b < n-2)
        (e : front n a = front n b) : a ≤ b := by
      by_contra g
      let v : Fin n := ⟨b,by omega⟩
      have h : v ∈ front n a := by simp [front,v]; omega
      rw [e] at h
      simp [front,v] at h
    have cl : L.card = n-2 := by
      unfold L
      rw [card_image_of_injOn,card_range]
      intro a ha b hb h
      exact le_antisymm (uniq (mem_range.mp ha) (mem_range.mp hb) h)
        (uniq (mem_range.mp hb) (mem_range.mp ha) h.symm)
    rw [← cl]
    apply card_le_card
    intro A hA
    have inc (C : Finset (Fin n)) (hc : C ⊆ X) : A ∪ C ∈ S :=
      mem_biUnion.mpr ⟨A,hA,mem_image.mpr ⟨C,mem_powerset.mpr hc,rfl⟩⟩
    have z := inc ∅ (empty_subset X)
    have u := inc {x} (by simp [X])
    have v := inc {y} (by simp [X])
    have w := inc {x,y} (by exact Subset.rfl)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hA
    have := mem_range.mp hk
    have ex : x ∉ front n k := by simp [front,x]; omega
    have ey : y ∉ front n k := by simp [front,y]; omega
    simp only [mem_face,mem_insert,xy,ex,ey,false_or,not_false_eq_true,true_and]
    simp only [union_insert,union_singleton,union_empty] at z u v w
    exact ⟨⟨z,u⟩,v,w⟩
end SplitFour

theorem two_weakly_compatible_square_maximum (n : ℕ) (hn : 7 ≤ n) :
    (∀ (S : Finset (Finset (Fin n))), split_sides_two_weakly_compatible S →
      ∀ x y r : Fin n, x ≠ y → r ≠ x → r ≠ y → (∀ B ∈ S, r ∉ B) →
        (SplitPuncture.face (SplitPuncture.face S x) y).card ≤ n - 2) ∧
    ∃ (S : Finset (Finset (Fin n))) (x y r : Fin n), x ≠ y ∧ r ≠ x ∧ r ≠ y ∧
      (∀ B ∈ S, r ∉ B) ∧ split_sides_two_weakly_compatible S ∧
      (SplitPuncture.face (SplitPuncture.face S x) y).card = n - 2 := by
  refine ⟨two_weakly_compatible_square_bound hn,?_⟩
  obtain ⟨S,x,y,r,xy,rx,ry,hr,hs,ge⟩ := SplitFour.family n hn
  exact ⟨S,x,y,r,xy,rx,ry,hr,hs,le_antisymm
    (two_weakly_compatible_square_bound hn S hs x y r xy rx ry hr) ge⟩
