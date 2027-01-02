import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoCommonOrders
import AFTD.Kb.Tcs.UlamTwoAxisOrders
import AFTD.Kb.Tcs.UlamTwoStarOrders
import AFTD.Kb.Tcs.UlamFourOrderStar
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_two_centers_sharp

Topic: combinatorics   Node: 1fa463f036ef

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/seven-orders.md. The auxiliary statement is not asserted by those papers.

For every Q containing at least four labels and two words a,b inducing distinct orders on Q at UBound.dist at most one, let F be a family such that every c in F is at distance at most one on Q from both centers. Then the number of different orders induced by F on Q, plus two, is at most twice the cardinality of Q.
-/

set_option maxHeartbeats 680000
open Finset UBound UPoint
namespace UCrossedOrders
variable {n : ℕ} {Q : Pool n} {x y z : Fin n} {a b c : Word n}

lemma only (yz : y ≠ z) (hy : Same a b (Q.erase y))
    (hz : Same a b (Q.erase z)) (bad : ¬Same a b Q) : ¬Side a b y z := by
  obtain ⟨j,hj,ne⟩ := UTwoCenters.change hy bad
  by_cases e : j = z
  · exact e ▸ ne
  exact (ne (hz y (mem_erase.mpr ⟨yz, by
    by_contra hyq
    rw [erase_eq_of_notMem hyq] at hy
    exact bad hy⟩) j (mem_erase.mpr ⟨e,(mem_erase.mp hj).2⟩))).elim

lemma crossing (yz : y ≠ z) (ax : Same a b (Q.erase x))
    (ca : Same a c (Q.erase y)) (cb : Same b c (Q.erase z))
    (out : ¬Same a c (Q.erase x)) : ¬Side a c y z := by
  apply only (Q:=Q.erase x) yz _ _ out
  · exact ca.mono (by
      rw [Finset.erase_right_comm]
      exact erase_subset _ _)
  · apply Same.trans (ax.mono (erase_subset _ _))
    exact cb.mono (by
      rw [Finset.erase_right_comm]
      exact erase_subset _ _)

lemma count (yz : y ≠ z) (ax : Same a b (Q.erase x)) (Y : Fam n)
    (stay : ∀ c ∈ Y, ¬Same a c (Q.erase x) ∧ Same a c (Q.erase y) ∧ Same b c (Q.erase z)) :
    (Y.image (fun c => UPoint.read c Q)).card ≤ 1 := by
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hu
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
  obtain ⟨co,cy,cz⟩ := stay c hc
  obtain ⟨do',dy,dz⟩ := stay d hd
  apply read_same
  by_contra ne
  have k := only yz (cy.symm.trans dy) (cz.symm.trans dz) ne
  have k₁ := crossing yz ax cy cz co
  have k₂ := crossing yz ax dy dz do'
  unfold Side at *
  tauto

end UCrossedOrders

theorem ulam_two_centers_sharp {n : ℕ} (Q : Pool n) (size : 4 ≤ Q.card) (a b : Word n)
    (ab : ¬Same a b Q) (near : UBound.dist a b Q ≤ 1)
    (F : Fam n) (ca : ∀ c ∈ F, UBound.dist a c Q ≤ 1)
    (cb : ∀ c ∈ F, UBound.dist b c Q ≤ 1) :
    (F.image (fun c => UPoint.read c Q)).card + 2 ≤ 2*Q.card := by
  classical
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
  let X := F.filter fun c => Same a c (Q.erase x)
  let Y := F.filter fun c => ¬Same a c (Q.erase x) ∧
    Same a c (Q.erase y) ∧ Same b c (Q.erase z)
  let Z := F.filter fun c => ¬Same a c (Q.erase x) ∧
    Same a c (Q.erase z) ∧ Same b c (Q.erase y)
  let ord (c : Word n) := UPoint.read c Q
  have sub : F ⊆ X ∪ (Y ∪ Z) := by
    intro c hc
    by_cases yes : Same a c (Q.erase x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,yes⟩)
    obtain ⟨u,v,hu,hv,forced⟩ := UTwoCenters.forced xq ax (ca _ hc) (cb _ hc) yes
    refine mem_union_right _ ?_
    rcases forced _ yq bad with h|h <;> rcases forced _ zq other with g|g
    · exact (zy (g.trans h.symm)).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,yes,h.symm ▸ hu,g.symm ▸ hv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,yes,g.symm ▸ hu,h.symm ▸ hv⟩)
    exact (zy (g.trans h.symm)).elim
  have hx : (X.image ord).card ≤ Q.card :=
    UTwoAxis.single (a:=a) xq X (fun _ h => (mem_filter.mp h).2)
  have hy : (Y.image ord).card ≤ 1 :=
    UCrossedOrders.count zy.symm ax Y (fun _ h => (mem_filter.mp h).2)
  have hz : (Z.image ord).card ≤ 1 :=
    UCrossedOrders.count zy ax Z (fun _ h => (mem_filter.mp h).2)
  have le := card_le_card (image_mono ord sub)
  rw [image_union,image_union] at le
  have h := le.trans (card_union_le _ _)
  have k := card_union_le (Y.image ord) (Z.image ord)
  change (F.image ord).card + 2 ≤ _
  omega
