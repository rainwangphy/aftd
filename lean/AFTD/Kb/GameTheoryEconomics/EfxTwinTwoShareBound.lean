import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinHighSeat
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_two_share_bound

Topic: fair_division   Node: 93d1dc64dfb7

Provenance: helper lemma. OP-7, IN-3967. Beyond the cap in efx_twin_three_reserves. Use the four-set bound and identical-row two-way division to relate the value of a free triple to the ordinal two-out-of-five maximin share. The latter is the maximum over five-way partitions of the sum of the two smallest parts measured by w.

Take three positive additive helper rows and a positive additive comparison row w on finitely many goods. Call a triple of disjoint sets free when two distinct helpers divide all remaining goods in mutual EFX and cover every one-good deletion of each free set. The pair of helpers may be chosen. Suppose every free triple contains a set of w-value at most r. In every five-way partition, the sum of the two smallest w-values is at most 2r. In particular the maximum of the least w-value of a free triple is at least half the two-out-of-five maximin share. No assumption about failure or completion of five-agent EFX is made.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {T A B J L : Bag m} {r : ℝ}

lemma forceFree (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r)
    (e : Pack L T A B J) (both : 2*r < EfxTwin.V w L + EfxTwin.V w T)
    (ha : r < EfxTwin.V w A) (hb : r < EfxTwin.V w B)
    (hj : r < EfxTwin.V w J)
    (g : Fin m) (hg : g ∈ L) (moved : r < EfxTwin.V w (insert g T)) (x : Covers (u 0) (L.erase g) A B J) : False := by
  have s : Split (L ∪ T) (L.erase g) (insert g T) := by
    simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨e.1.symm,rfl⟩ hg).rev
  have le : EfxTwin.V (u 0) (L.erase g) ≤ EfxTwin.V (u 0) (insert g T) := by
    by_contra! bad
    exact noFour hu hw cap (S:=L.erase g) ⟨0,_,_,_,_,recut e s,⟨pass_le (hu 0) bad.le,x⟩,
      moved,ha,hb,hj⟩
  obtain ⟨P,Q,d,p,q,pq,qp⟩ := floorcut (hu 0) (hu 0) s le_rfl le
    (s:=EfxTwin.V (u 0) (L.erase g)) (by linarith only [s.sum (u 0),le])
  have cov {D : Bag m} (k : EfxTwin.V (u 0) (L.erase g) ≤ EfxTwin.V (u 0) D) :
      Covers (u 0) D A B J :=
    ⟨fun _ h => (x.1 _ h).trans k,fun _ h => (x.2.1 _ h).trans k,fun _ h => (x.2.2 _ h).trans k⟩
  have orig : Split (L ∪ T) L T := ⟨e.1,rfl⟩
  have up : r < EfxTwin.V w P ∨ r < EfxTwin.V w Q := by
    by_contra! fail
    linarith only [orig.sum w,d.sum w,fail.1,fail.2,both]
  rcases up with h|h
  · exact noFour hu hw cap (S:=Q) ⟨0,_,_,_,_,recut e d.rev,⟨qp,cov q⟩,h,ha,hb,hj⟩
  exact noFour hu hw cap (S:=P) ⟨0,_,_,_,_,recut e d,⟨pq,cov p⟩,h,ha,hb,hj⟩

def FourRich (w : Row m) (r : ℝ) (T : Bag m) :=
  ∃ L A B J, Pack L T A B J ∧ ∀ X ∈ ({L,A,B,J} : Finset (Bag m)),
    r < EfxTwin.V w X ∧ 2*r < EfxTwin.V w X + EfxTwin.V w T

lemma pushHeavy (hw : Pos w) (e : Pack L T A B J)
    (both : 2*r < EfxTwin.V w L + EfxTwin.V w T)
    (ha : r < EfxTwin.V w A ∧ 2*r < EfxTwin.V w A + EfxTwin.V w T)
    (hb : r < EfxTwin.V w B ∧ 2*r < EfxTwin.V w B + EfxTwin.V w T)
    (hj : r < EfxTwin.V w J ∧ 2*r < EfxTwin.V w J + EfxTwin.V w T)
    (maximal : ∀ U, FourRich w r U → U.card ≤ T.card) (g) (hg : g ∈ L) :
    r < EfxTwin.V w (insert g T) := by
  have ng := disjoint_left.mp e.1 hg
  have inc := sm hw (ssubset_insert ng)
  have s : Split (L ∪ T) (L.erase g) (insert g T) := by
    simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨e.1.symm,rfl⟩ hg).rev
  have orig : Split (L ∪ T) L T := ⟨e.1,rfl⟩
  have sumlt : 2*r < EfxTwin.V w (L.erase g) + EfxTwin.V w (insert g T) := by
    rw [s.sum,← orig.sum]
    exact both
  by_contra! small
  apply (card_lt_card (ssubset_insert ng)).not_ge
  apply maximal
  refine ⟨_,_,_,_,recut e s,?_⟩
  intro X hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with hh|hh|hh|hh <;> subst X
  · exact ⟨by linarith only [small,sumlt],sumlt⟩
  · exact ⟨ha.1,by linarith only [inc,ha.2]⟩
  · exact ⟨hb.1,by linarith only [inc,hb.2]⟩
  exact ⟨hj.1,by linarith only [inc,hj.2]⟩

lemma impossibleFour (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r)
    (h : FourRich w r T) : False := by
  classical
  obtain ⟨U,mem,topcard⟩ := (univ.filter (FourRich w r)).exists_max_image card
    ⟨T,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨L,A,B,J,e,rich⟩ := (mem_filter.mp mem).2
  have mx (S) (hs : FourRich w r S) := topcard S (mem_filter.mpr ⟨mem_univ _,hs⟩)
  have hL := rich L (by simp)
  have ha := rich A (by simp)
  have hb := rich B (by simp)
  have hj := rich J (by simp)
  let f := u 0
  obtain ⟨D,hd,top⟩ := ({L,A,B,J} : Finset (Bag m)).exists_max_image (price f ∅) ⟨L,by simp⟩
  have ok {P X : Bag m} (hp : P ∈ ({L,A,B,J} : Finset (Bag m)))
      (h : price f ∅ D ≤ EfxTwin.V f X) : Pass f X P :=
    fun _ he => (erasePrice he).trans ((top P hp).trans h)
  have up : EfxTwin.V f U < price f ∅ D := by
    by_contra! bad
    exact noFour hu hw cap (S:=U) ⟨0,_,_,_,_,packRev e,
      ⟨ok (by simp) bad,ok (by simp) bad,ok (by simp) bad,ok (by simp) bad⟩,hL.1,ha.1,hb.1,hj.1⟩
  obtain ⟨a,ad,-⟩ := lt_price ((sm (hu 0)).monotone (empty_subset U)) up
  obtain ⟨g,gd,ge⟩ := D.exists_max_image (fun z => EfxTwin.V f (D.erase z)) ⟨a,ad⟩
  have pay := priceLe ((sm (hu 0)).monotone (empty_subset (D.erase g))) ge
  have pl := ok (P:=L) (by simp) pay
  have pa := ok (P:=A) (by simp) pay
  have pb := ok (P:=B) (by simp) pay
  have pj := ok (P:=J) (by simp) pay
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with eq|eq|eq|eq <;> subst D
  · exact forceFree hu hw cap e hL.2 ha.1 hb.1 hj.1 g gd
      (pushHeavy hw e hL.2 ha hb hj mx g gd) ⟨pa,pb,pj⟩
  · exact forceFree hu hw cap (packA e) ha.2 hL.1 hb.1 hj.1 g gd
      (pushHeavy hw (packA e) ha.2 hL hb hj mx g gd) ⟨pl,pb,pj⟩
  · exact forceFree hu hw cap (packA (packRot e)) hb.2 hL.1 hj.1 ha.1 g gd
      (pushHeavy hw (packA (packRot e)) hb.2 hL hj ha mx g gd) ⟨pl,pj,pa⟩
  exact forceFree hu hw cap (packA (packRot (packRot e))) hj.2 hL.1 ha.1 hb.1 g gd
    (pushHeavy hw (packA (packRot (packRot e))) hj.2 hL ha hb mx g gd) ⟨pl,pa,pb⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_two_share_bound {m : ℕ} {u : Rows m} {w : Row m} {T A B J L : Bag m} {r : ℝ}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w r)
    (e : Pack L T A B J)
    (least : ∀ X ∈ ({L,A,B,J} : Finset (Bag m)), EfxTwin.V w T ≤ EfxTwin.V w X) :
    ∃ D ∈ ({L,A,B,J} : Finset (Bag m)), EfxTwin.V w T + EfxTwin.V w D ≤ 2*r := by
  by_contra! fail
  apply impossibleFour hu hw cap (T:=T)
  refine ⟨L,A,B,J,e,?_⟩
  intro X hx
  constructor <;> linarith only [least X hx,fail X hx]
