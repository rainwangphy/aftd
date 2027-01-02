import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoStarOrders
import AFTD.Kb.Tcs.UlamTwoAxisOrders
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamFourOrderStar
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_two_common_orders

Topic: combinatorics   Node: 0c3930857b45

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let Q be a pool of at least six labels in Fin n. Let a,b be words with different orders on Q and UBound.dist a b Q ≤ 1. Suppose every c in a family F has UBound.dist a c Q ≤ 1 and UBound.dist b c Q ≤ 1. Then (F.image (fun c => UPoint.read c Q)).card + 2 ≤ 2*Q.card.
-/

set_option maxHeartbeats 850000
namespace UTwoCenters
open Finset UBound UPoint
variable {n : ℕ} {Q : Pool n} {x y z : Fin n} {a b c : Word n}

lemma change (ax : Same a b (Q.erase x)) (bad : ¬Same a b Q) :
    ∃ y ∈ Q.erase x, ¬Side a b x y := by
  by_contra! none
  apply bad
  exact (ins ax none).mono (by intro v hv; by_cases h : v = x <;> simp [h,hv])

lemma forced (xq : x ∈ Q) (ax : Same a b (Q.erase x))
    (ca : UBound.dist a c Q ≤ 1) (cb : UBound.dist b c Q ≤ 1)
    (fail : ¬Same a c (Q.erase x)) :
    ∃ u v, Same a c (Q.erase u) ∧ Same b c (Q.erase v) ∧
      ∀ y ∈ Q, ¬Side a b x y → y = u ∨ y = v := by
  have au : ¬Same a c Q := fun h => fail (h.mono (erase_subset _ _))
  have bv : ¬Same b c Q := fun h => fail (ax.trans (h.mono (erase_subset _ _)))
  obtain ⟨u,_,hu⟩ := UGapClique.center ca au
  obtain ⟨v,_,hv⟩ := UGapClique.center cb bv
  have xu : x ≠ u := fun h => fail (h.symm ▸ hu)
  have xv : x ≠ v := fun h => fail (ax.trans (h.symm ▸ hv))
  refine ⟨u,v,hu,hv,fun y yq e => ?_⟩
  by_contra! diff
  exact e ((hu x (mem_erase.mpr ⟨xu,xq⟩) y (mem_erase.mpr ⟨diff.1,yq⟩)).trans
    (hv x (mem_erase.mpr ⟨xv,xq⟩) y (mem_erase.mpr ⟨diff.2,yq⟩)).symm)
end UTwoCenters
open Finset UBound UPoint

theorem ulam_two_common_orders {n : ℕ} (Q : Pool n) (size : 6 ≤ Q.card) (a b : Word n)
    (ab : ¬Same a b Q) (near : UBound.dist a b Q ≤ 1)
    (F : Fam n) (ca : ∀ c ∈ F, UBound.dist a c Q ≤ 1)
    (cb : ∀ c ∈ F, UBound.dist b c Q ≤ 1) :
    (F.image (fun c => UPoint.read c Q)).card + 2 ≤ 2*Q.card := by
  obtain ⟨x,xq,ax⟩ := UGapClique.center near ab
  obtain ⟨y,hy,bad⟩ := UTwoCenters.change ax ab
  obtain ⟨yx,yq⟩ := mem_erase.mp hy
  by_cases ay : Same a b (Q.erase y)
  · apply ulam_two_star_orders Q x y xq yq a b ab ax ay F
    intro c cf
    by_cases yes : Same a c (Q.erase x)
    · exact Or.inl yes
    obtain ⟨u,v,hu,hv,forced⟩ := UTwoCenters.forced xq ax (ca _ cf) (cb _ cf) yes
    refine Or.inr ?_
    rcases forced _ yq bad with eq|eq
    · exact eq.symm ▸ hu
    exact ay.trans (eq.symm ▸ hv)
  have flip : ∃ z ∈ Q.erase y, ¬Side a b x z := by
    have ax' : Same a b ((Q.erase y).erase x) :=
      ax.mono (by intro k h; exact mem_erase.mpr ⟨(mem_erase.mp h).1,
        (mem_erase.mp (mem_erase.mp h).2).2⟩)
    obtain ⟨z,hz,ne⟩ := UTwoCenters.change ax' ay
    exact ⟨z,(mem_erase.mp hz).2,ne⟩
  obtain ⟨z,hz,other⟩ := flip
  obtain ⟨zy,zq⟩ := mem_erase.mp hz
  have bound := ulam_two_axis_orders Q x y z xq zy.symm a b F (by
    intro c cf
    by_cases yes : Same a c (Q.erase x)
    · exact Or.inl yes
    obtain ⟨u,v,hu,hv,forced⟩ := UTwoCenters.forced xq ax (ca _ cf) (cb _ cf) yes
    rcases forced _ yq bad with h|h <;> rcases forced _ zq other with g|g
    · exact (zy (g.trans h.symm)).elim
    · exact .inr (.inl ⟨h.symm ▸ hu,g.symm ▸ hv⟩)
    · exact .inr (.inr ⟨g.symm ▸ hu,h.symm ▸ hv⟩)
    exact (zy (g.trans h.symm)).elim)
  omega
