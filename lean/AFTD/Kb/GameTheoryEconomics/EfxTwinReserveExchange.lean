import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinCommonSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_reserve_exchange

Topic: fair_division   Node: b8e218aad684

Provenance: helper lemma. OP-7, IN-3999. Exchange step toward efx_twin_minimum_return when T gives back one good. Apply efx_twin_common_seat and efx_twin_shared_deletions to a second pair formed by two minimal improvements.

In the Returns setting for three positive additive helper rows at prices F and M, take a shortest pair X,Y for distinct helpers i,j above M on the exterior R, missing k and leaving exactly one good g unassigned. Assume j passes the deletions of X with g added, and i values every member of X at least at g. Keep F for i,j and allow a price G(k) for k at least the value of X and greater than that of Y to k. At these prices suppose the pool R together with T admits neither a witness nor a complete EFX allocation. Replace any good s of T by g. If i values the resulting bundle at least at X and its deletions at most at F(i), and j passes these deletions from Y, then k values the resulting bundle strictly below G(k).
-/

set_option maxHeartbeats 1300000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {D R T X Y Z W P Q H S B : Bag m} {F M : I → ℝ} {i j k : I}
  {g s x : Fin m}

lemma otherCheap (hu : ∀ r, Pos (u r)) (closed : ¬ OpenMarket u F (D ∪ P ∪ W))
    (d : Apart i j k) (dp : Disjoint D P) (dw : Disjoint D W) (pw : Disjoint P W)
    (ip : Take u F i P W) (idp : Take u F i D P) (idw : Pass (u i) D W)
    (jp : EfxTwin.V (u j) P ≤ F j)
    (kp : Take u F k P W) (kw : EfxTwin.V (u k) P ≤ EfxTwin.V (u k) W)
    (kd : EfxTwin.V (u k) D ≤ EfxTwin.V (u k) P) :
    EfxTwin.V (u j) W < F j := by
  classical
  by_contra! jw
  have jwp : Take u F j W P := ⟨jw,pass_le (hu j) (jp.trans jw)⟩
  have kwp : Take u F k W P := ⟨kp.1.trans kw,pass_le (hu k) kw⟩
  let win (U : Bag m) := EfxTwin.V (u i) P ≤ EfxTwin.V (u i) U ∨
    EfxTwin.V (u j) W ≤ EfxTwin.V (u j) U
  by_cases hit : win D
  · obtain ⟨H,h,best⟩ := (D.powerset.filter win).exists_min_image card
      ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hit⟩⟩
    obtain ⟨sub,how⟩ := mem_filter.mp h
    have hd := mem_powerset.mp sub
    have low (a) (ha : a ∈ H) : ¬ win (H.erase a) := by
      intro e
      exact (card_erase_lt_of_mem ha).not_ge (best _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hd),e⟩))
    have all : H ∪ P ∪ W ⊆ D ∪ P ∪ W :=
      union_subset_union (union_subset_union hd Subset.rfl) Subset.rfl
    have kh := ((sm (hu k)).monotone hd).trans kd
    apply closed
    left
    rcases how with e|e
    · exact ⟨i,k,j,H,P,W,⟨d.2.1,d.1,d.2.2.symm⟩,dp.mono_left hd,dw.mono_left hd,pw,
        all,e,ip,kp,pass_le (hu k) kh,jwp,fun a ha =>
          (lt_of_not_ge (fun t => low a ha (.inr t))).le⟩
    exact ⟨j,k,i,H,W,P,⟨d.2.2,d.1.symm,d.2.1.symm⟩,dw.mono_left hd,dp.mono_left hd,pw.symm,
      by rwa [union_right_comm H],e,jwp,kwp,pass_le (hu k) (kh.trans kw),ip,fun a ha =>
        (lt_of_not_ge (fun t => low a ha (.inl t))).le⟩
  exact closed (.inr ⟨i,k,j,D,P,W,⟨d.2.1,d.1,d.2.2.symm⟩,dp,dw,pw,rfl,
    idp,idw,⟨kp.1,pass_le (hu k) kd⟩,kp.2,
    ⟨jw,pass_le (hu j) (lt_of_not_ge (fun t => hit (.inr t))).le⟩,jwp.2⟩)

lemma trimPay {f : Row m} {v : ℝ} (win : v ≤ EfxTwin.V f D) :
    ∃ U ⊆ D, v ≤ EfxTwin.V f U ∧ ∀ a ∈ U, EfxTwin.V f (U.erase a) ≤ v := by
  obtain ⟨U,h,best⟩ := (D.powerset.filter fun H => v ≤ EfxTwin.V f H).exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,win⟩⟩
  obtain ⟨sub,how⟩ := mem_filter.mp h
  have hd := mem_powerset.mp sub
  refine ⟨U,hd,how,fun a ha => ?_⟩
  by_contra! e
  exact (card_erase_lt_of_mem ha).not_ge (best _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hd),e.le⟩))


lemma fullInsert (f : Row m) (h : s ∉ X) :
    EfxTwin.V f (insert s X) = f s + EfxTwin.V f X := sum_insert h

lemma markSide (h : ¬ Pass (u j) Y (insert s X)) (ns : s ∉ X)
    (small : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Y) :
    ∃ x ∈ X, EfxTwin.V (u j) Y < EfxTwin.V (u j) (X.erase x) + u j s := by
  unfold Pass at h
  push Not at h
  obtain ⟨x,hx,b⟩ := h
  have ne : s ≠ x := by
    rintro rfl
    rw [erase_insert ns] at b
    exact b.not_ge small
  rw [erase_insert_of_ne ne,fullInsert _ (fun e => ns (mem_erase.mp e).2),add_comm] at b
  exact ⟨x,(mem_insert.mp hx).resolve_left ne.symm,b⟩

lemma reserveObjectionCut (hu : ∀ r, Pos (u r)) (ns : s ∉ X)
    (small : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Y)
    (reject : ¬ Pass (u j) Y (insert s X))
    (shift : ∃ x ∈ X, F k ≤ EfxTwin.V (u k) (X.erase x) + u k g)
    (pay : ∀ x ∈ X, ∀ C ⊆ insert s (X.erase x),
      EfxTwin.V (u k) P ≤ EfxTwin.V (u k) C → ¬ Pass (u j) Y C) :
    ∃ x ∈ X, ∃ Z B, Split (X.erase x) Z B ∧
      EfxTwin.V (u j) Y < EfxTwin.V (u j) Z + u j s ∧
      F k + u k s ≤ EfxTwin.V (u k) P + u k g + EfxTwin.V (u k) B := by
  by_cases cash : F k + u k s ≤ EfxTwin.V (u k) P + u k g
  · obtain ⟨x,hx,win⟩ := markSide reject ns small
    refine ⟨x,hx,_,∅,⟨disjoint_empty_right _,union_empty _⟩,win,?_⟩
    simpa [EfxTwin.V,additive_valuation] using cash
  obtain ⟨x,hx,hi⟩ := shift
  have sx : s ∉ X.erase x := fun e => ns (mem_erase.mp e).2
  have strong : EfxTwin.V (u k) P ≤ EfxTwin.V (u k) (insert s (X.erase x)) := by
    rw [fullInsert _ sx]
    linarith only [cash,hi]
  obtain ⟨C,sub,c,low⟩ := trimPay strong
  have fail := pay x hx C sub c
  unfold Pass at fail
  push Not at fail
  obtain ⟨y,yc,win⟩ := fail
  let Z := (C.erase y).erase s
  have z : Z ⊆ X.erase x := by
    intro a ha
    obtain ⟨ne,ha⟩ := mem_erase.mp ha
    exact (mem_insert.mp (sub (mem_erase.mp ha).2)).resolve_left ne
  have mem : s ∈ C.erase y := by
    by_contra n
    have eq : Z = C.erase y := erase_eq_of_notMem n
    rw [← eq] at win
    exact win.not_ge (((sm (hu j)).monotone (z.trans (erase_subset _ _))).trans small)
  have val (r) : EfxTwin.V (u r) Z + u r s = EfxTwin.V (u r) (C.erase y) :=
    sum_erase_add _ _ mem
  have b : Split (X.erase x) Z (X.erase x \ Z) :=
    ⟨disjoint_sdiff_self_right,union_sdiff_of_subset z⟩
  refine ⟨x,hx,Z,_,b,by rwa [val],?_⟩
  linarith only [low y yc,val k,b.sum (u k),hi]

variable {G : I → ℝ}

lemma paidOpposite (hu : ∀ r, Pos (u r)) (d : Apart i j k)
    (shut : ¬ OpenMarket u G (P ∪ (X ∪ S))) (px : Disjoint P X)
    (ps : Disjoint P S) (xs : Disjoint X S)
    (ix : Take u G i X P) (ip : G i ≤ EfxTwin.V (u i) P) (isx : EfxTwin.V (u i) S ≤ G i)
    (js : Take u G j S X) (jp : EfxTwin.V (u j) P ≤ G j)
    (kp : Take u G k P X)
    (half : EfxTwin.V (u k) (X ∪ S) < 2 * EfxTwin.V (u k) P) :
    ∃ W ⊆ S, EfxTwin.V (u k) P ≤ EfxTwin.V (u k) W ∧
      EfxTwin.V (u j) W < G j ∧ EfxTwin.V (u k) (X ∪ (S \ W)) ≤ EfxTwin.V (u k) P := by
  have high : EfxTwin.V (u k) P ≤ EfxTwin.V (u k) S := by
    by_contra! low
    exact shut (.inr ⟨i,k,j,X,P,S,⟨d.2.1,d.1,d.2.2.symm⟩,px.symm,xs,ps,
      by rw [union_comm X,union_assoc],ix,pass_le (hu i) (isx.trans ix.1),kp,
      pass_le (hu k) low.le,js,pass_le (hu j) (jp.trans js.1)⟩)
  obtain ⟨W,ws,win,trim⟩ := trimPay high
  let D := X ∪ (S \ W)
  have xd : X ⊆ D := subset_union_left
  have dw : Disjoint D W := disjoint_union_left.mpr ⟨xs.mono_right ws,sdiff_disjoint⟩
  have eq : D ∪ W = X ∪ S := by unfold D; rw [union_assoc,sdiff_union_of_subset ws]
  have sum := Split.sum (show Split (X ∪ S) D W from ⟨dw,eq⟩) (u k)
  have low : EfxTwin.V (u k) D ≤ EfxTwin.V (u k) P := by linarith only [sum,half,win]
  have dp : Disjoint D P := disjoint_union_left.mpr
    ⟨px.symm,ps.symm.mono_left sdiff_subset⟩
  have iw := ((sm (hu i)).monotone ws).trans isx
  have inc := (sm (hu i)).monotone xd
  refine ⟨W,ws,win,otherCheap hu ?_ d dp dw (ps.mono_right ws)
    ⟨ip,pass_le (hu i) (iw.trans ip)⟩
    ⟨ix.1.trans inc,fun a ha => (ix.2 a ha).trans inc⟩
    (pass_le (hu i) (iw.trans (ix.1.trans inc))) jp ⟨kp.1,trim⟩ win low,low⟩
  rwa [union_comm D,union_assoc,eq]

lemma splitSmall (hu : ∀ r, Pos (u r)) (d : Apart i j k)
    (shut : ¬ OpenMarket u G (P ∪ D)) (pd : Disjoint P D)
    (wd : W ⊆ D) (ud : H ⊆ D) (wh : Disjoint W H)
    (ip : G i ≤ EfxTwin.V (u i) P) (iw : EfxTwin.V (u i) W ≤ G i)
    (jp : EfxTwin.V (u j) P ≤ G j) (jw : EfxTwin.V (u j) W ≤ G j)
    (jh : G j ≤ EfxTwin.V (u j) H)
    (kp : G k ≤ EfxTwin.V (u k) P) (kw : EfxTwin.V (u k) P ≤ EfxTwin.V (u k) W)
    (kh : EfxTwin.V (u k) H ≤ EfxTwin.V (u k) P) :
    EfxTwin.V (u i) P < EfxTwin.V (u i) H := by
  by_contra! low
  have all : W ∪ P ∪ H ⊆ P ∪ D := by
    rw [union_comm W,union_assoc]
    exact union_subset_union Subset.rfl (union_subset wd ud)
  exact shut (.inl ⟨k,i,j,W,P,H,⟨d.2.1.symm,d.2.2.symm,d.1⟩,(pd.mono_right wd).symm,
    wh,pd.mono_right ud,all,kw,⟨kp,pass_le (hu k) kh⟩,
    ⟨ip,pass_le (hu i) low⟩,pass_le (hu i) (iw.trans ip),
    ⟨jh,pass_le (hu j) (jp.trans jh)⟩,pass_le (hu j) (jw.trans jh)⟩)


lemma extShift (h : Returns u F M R T) (d : Apart i j k) (p : Shortest u M R X Y i j)
    (tot : insert g X ∪ Y = R) (gx : g ∉ X) (gy : g ∉ Y) (accept : Pass (u j) Y (insert g X)) :
    ∃ x ∈ X, F k ≤ EfxTwin.V (u k) (X.erase x) + u k g := by
  have inc := (sm (h.pos i)).monotone (subset_insert g X)
  have high := h.block i j k _ _ d (show Support u R F i j (insert g X) Y from
    ⟨⟨disjoint_insert_left.mpr ⟨gy,p.1.xy⟩,tot⟩,((h.cap i).trans_lt p.1.ix).trans_le inc,
      (h.cap j).trans_lt p.1.jy,fun a ha => (p.1.ip a ha).trans inc,accept⟩)
  obtain ⟨kx,ky⟩ := p.missing h d
  have small := (h.priceBound k Y).trans (ky.le.trans (h.cap k))
  have hit : M k < price (u k) ∅ (insert g X) :=
    lt_of_not_ge (fun t => high.not_ge (max_le t small))
  obtain ⟨x,hx,win⟩ := lt_price
    (((sm (h.pos k)).monotone (empty_subset X)).trans (kx.le.trans (h.cap k))) hit
  have ne : g ≠ x := by
    rintro rfl
    rw [erase_insert gx] at win
    exact win.not_ge (kx.le.trans (h.cap k))
  rw [erase_insert_of_ne ne,fullInsert _ (fun e => gx (mem_erase.mp e).2),add_comm] at win
  exact ⟨x,(mem_insert.mp hx).resolve_left ne.symm,(h.cap k).trans win.le⟩

lemma splitMark (hu : ∀ r, Pos (u r)) (d : Apart i j k)
    (shut : ¬ OpenMarket u G (P ∪ (X ∪ insert s Y)))
    (pd : Disjoint P (X ∪ insert s Y)) (xy : Disjoint X (insert s Y)) (sy : s ∉ Y)
    (gx : g ∉ X) (accept : Pass (u j) Y (insert g X))
    (cheap : ∀ x ∈ X, u i g ≤ u i x) (small : u i s ≤ u i g)
    (ix : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) P)
    (ip : Take u G i P Y) (jp : Take u G j Y P) (kp : Take u G k P Y)
    (jx : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Y)
    (reject : ¬ Pass (u j) Y (insert s X))
    (shift : ∃ x ∈ X, F k ≤ EfxTwin.V (u k) (X.erase x) + u k g) :
    ∃ x ∈ X, ∃ Z B, Split (X.erase x) Z B ∧
      EfxTwin.V (u j) Y < EfxTwin.V (u j) Z + u j s ∧
      EfxTwin.V (u j) B + u j g < u j s ∧
      F k + u k s ≤ EfxTwin.V (u k) P + u k g + EfxTwin.V (u k) B := by
  have ns := (disjoint_insert_right.mp xy).1
  have stop : ∀ x ∈ X, ∀ C ⊆ insert s (X.erase x),
      EfxTwin.V (u k) P ≤ EfxTwin.V (u k) C → ¬ Pass (u j) Y C := by
    intro x hx C sub win pass
    have sub' : C ⊆ X ∪ insert s Y := sub.trans
      (insert_subset (mem_union_right _ (mem_insert_self _ _)) ((erase_subset _ _).trans subset_union_left))
    have cy : Disjoint C Y := (disjoint_insert_left.mpr
      ⟨sy,(disjoint_insert_right.mp xy).2.mono_left (erase_subset x X)⟩).mono_left sub
    have yd : Y ⊆ X ∪ insert s Y := (subset_insert _ _).trans subset_union_right
    have le : EfxTwin.V (u i) C ≤ EfxTwin.V (u i) P := by
      have c := (sm (hu i)).monotone sub
      rw [fullInsert _ (fun t => ns (mem_erase.mp t).2)] at c
      have sum : EfxTwin.V (u i) (X.erase x) + u i x = EfxTwin.V (u i) X := sum_erase_add _ _ hx
      linarith only [c,sum,small,cheap x hx,ix]
    have all : C ∪ P ∪ Y ⊆ P ∪ (X ∪ insert s Y) := by
      rw [union_comm C,union_assoc]
      exact union_subset_union Subset.rfl (union_subset sub' yd)
    exact shut (.inl ⟨k,i,j,C,P,Y,⟨d.2.1.symm,d.2.2.symm,d.1⟩,(pd.mono_right sub').symm,
      cy,pd.mono_right yd,all,win,kp,ip,pass_le (hu i) le,jp,pass⟩)
  obtain ⟨x,hx,Z,B,eq,win,cash⟩ := reserveObjectionCut hu ns jx reject shift stop
  refine ⟨x,hx,Z,B,eq,win,?_,cash⟩
  have h := accept x (mem_insert_of_mem hx)
  rw [erase_insert_of_ne (show g ≠ x from fun t => gx (t.symm ▸ hx)),
    fullInsert _ (fun t => gx (mem_erase.mp t).2)] at h
  linarith only [win,h,eq.sum (u j)]


lemma mixedPay (h : Returns u F M R T) (d : Apart i j k)
    (p : Shortest u M R X Y i j) (tot : insert g X ∪ Y = R) (gx : g ∉ X) (gy : g ∉ Y)
    (accept : Pass (u j) Y (insert g X)) (cheap : ∀ x ∈ X, u i g ≤ u i x)
    (sx : s ∉ X) (sy : s ∉ Y)
    (shut : ¬ OpenMarket u G (P ∪ (X ∪ insert s Y)))
    (pd : Disjoint P (X ∪ insert s Y)) (gi : G i = F i) (gj : G j = F j)
    (kx : EfxTwin.V (u k) X ≤ G k) (ky : EfxTwin.V (u k) Y < G k)
    (win : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) P) (cost : rate u G i P ≤ G i)
    (small : u i s ≤ u i g) (js : EfxTwin.V (u j) P + u j s ≤ G j + u j g)
    (pass : Pass (u j) Y P) (kp : G k ≤ EfxTwin.V (u k) P) :
    ∃ x ∈ X, ∃ Z B W, Split (X.erase x) Z B ∧
      EfxTwin.V (u j) Y < EfxTwin.V (u j) Z + u j s ∧
      EfxTwin.V (u j) B + u j g < u j s ∧
      F k + u k s ≤ EfxTwin.V (u k) P + u k g + EfxTwin.V (u k) B ∧
      W ⊆ insert s Y ∧ s ∈ W ∧ EfxTwin.V (u k) P ≤ EfxTwin.V (u k) W ∧
      EfxTwin.V (u j) W < G j ∧ EfxTwin.V (u k) (X ∪ (insert s Y \ W)) ≤ EfxTwin.V (u k) P ∧
      EfxTwin.V (u i) (insert s Y) ≤ G i ∧ EfxTwin.V (u j) P ≤ G j := by
  have hu := h.pos
  have xy := p.1.xy
  have xs := disjoint_insert_right.mpr ⟨sx,xy⟩
  have ix : G i ≤ EfxTwin.V (u i) X := gi.le.trans (p.1.first h).1
  have jy : G j ≤ EfxTwin.V (u j) Y := gj.le.trans (p.1.flip.first h).1
  have ip : Take u G i P Y := ⟨ix.trans win,fun a ha => (p.1.ip a ha).trans win⟩
  have jp : Take u G j Y P := ⟨jy,pass⟩
  have xp : Take u G i X P := (canPay hu).mpr (cost.trans ix)
  have yd : Y ⊆ X ∪ insert s Y := (subset_insert _ _).trans subset_union_right
  obtain ⟨-,ib,kb,bad⟩ := forceHalf hu shut d pd xy subset_union_left yd ip
    ⟨kp,pass_le (hu k) (ky.le.trans kp)⟩ xp p.1.ip jp
  have diff : (X ∪ insert s Y) \ Y = insert s X := by
    ext a
    simp only [mem_sdiff,mem_union,mem_insert]
    have hh : a ∈ X → a ∉ Y := fun t => disjoint_left.mp xy t
    grind
  rw [diff] at bad
  obtain ⟨x,hx,Z,B,eq,z,b,e⟩ := splitMark hu d shut pd xs sy gx accept cheap small win
    ip jp ⟨kp,pass_le (hu k) (ky.le.trans kp)⟩ ((p.cross h d).le.trans (p.1.flip.first h).1)
    bad (extShift h d p tot gx gy accept)
  have nn := ((sm (hu j)).monotone (empty_subset B))
  have zero : EfxTwin.V (u j) ∅ = 0 := sum_empty
  have jp' : EfxTwin.V (u j) P ≤ G j := by linarith only [js,b,nn,zero]
  have smallY : EfxTwin.V (u i) (insert s Y) ≤ G i := by
    have sum := (show Split (X ∪ insert s Y) X (insert s Y) from ⟨xs,rfl⟩).sum (u i)
    linarith only [ix,sum,ib,cost]
  have smallK : rate u G k P ≤ EfxTwin.V (u k) P := max_le kp (h.priceBound _ _)
  have hi := (sm (hu j)).monotone (subset_insert s Y)
  obtain ⟨W,ws,w,jw,t⟩ := paidOpposite hu d shut (disjoint_union_right.mp pd).1
    (disjoint_union_right.mp pd).2 xs xp ip.1 smallY
    ⟨jy.trans hi,fun a ha => (p.1.jp a ha).trans hi⟩ jp' ⟨kp,pass_le (hu k) (kx.trans kp)⟩
    (by linarith only [kb,smallK])
  refine ⟨x,hx,Z,B,W,eq,z,b,e,ws,?_,w,jw,t,smallY,jp'⟩
  by_contra no
  have wy : W ⊆ Y := fun _ t => (mem_insert.mp (ws t)).resolve_left (fun e => no (e ▸ t))
  exact ky.not_ge ((kp.trans w).trans ((sm (hu k)).monotone wy))


lemma mixImpossible (h : Returns u F M R T) (d : Apart i j k)
    (p : Shortest u M R X Y i j) (tot : insert g X ∪ Y = R) (gx : g ∉ X) (gy : g ∉ Y)
    (accept : Pass (u j) Y (insert g X)) (cheap : ∀ x ∈ X, u i g ≤ u i x)
    (sx : s ∉ X) (sy : s ∉ Y)
    (shut : ¬ OpenMarket u G (P ∪ (X ∪ insert s Y)))
    (pd : Disjoint P (X ∪ insert s Y)) (gi : G i = F i) (gj : G j = F j)
    (kx : EfxTwin.V (u k) X ≤ G k) (ky : EfxTwin.V (u k) Y < G k)
    (win : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) P) (cost : rate u G i P ≤ G i)
    (small : u i s ≤ u i g) (js : EfxTwin.V (u j) P + u j s ≤ G j + u j g)
    (ks : EfxTwin.V (u k) P + u k s ≤ F k + u k g)
    (pass : Pass (u j) Y P) (kp : G k ≤ EfxTwin.V (u k) P) : False := by
  obtain ⟨x,hx,Z,B,W,eq,z,b,e,ws,sw,kw,jw,low,iy,jp⟩ :=
    mixedPay h d p tot gx gy accept cheap sx sy shut pd gi gj kx ky win cost small js pass kp
  let C := insert s Y \ W
  let Q := W.erase s
  have xy := p.1.xy
  have cq : Split Y C Q := by
    have ww (a) (ha : a ∈ W) := mem_insert.mp (ws ha)
    constructor
    · exact disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_erase.mp hb).2
    ext a
    specialize ww a
    simp only [C,Q,mem_union,mem_sdiff,mem_insert,mem_erase]
    grind
  have cY : C ⊆ Y := subset_union_left.trans cq.2.subset
  have qY : Q ⊆ Y := subset_union_right.trans cq.2.subset
  have zx : Z ⊆ X.erase x := subset_union_left.trans eq.2.subset
  have bx : B ⊆ X.erase x := subset_union_right.trans eq.2.subset
  have zX := zx.trans (erase_subset _ _)
  have bX := bx.trans (erase_subset _ _)
  have sumW (r) : EfxTwin.V (u r) Q + u r s = EfxTwin.V (u r) W := sum_erase_add _ _ sw
  have sumX (r) : EfxTwin.V (u r) Z + EfxTwin.V (u r) B + u r x = EfxTwin.V (u r) X := by
    rw [eq.sum]; exact sum_erase_add _ _ hx
  have sumZ (r) : EfxTwin.V (u r) Z + EfxTwin.V (u r) C = EfxTwin.V (u r) (Z ∪ C) :=
    (show Split (Z ∪ C) Z C from ⟨xy.mono zX cY,rfl⟩).sum _
  have high : F j ≤ EfxTwin.V (u j) (Z ∪ C) := by
    linarith only [sumZ j,z,jw,cq.sum (u j),sumW j,(p.1.flip.first h).1,gj]
  obtain ⟨H,sub,jh,trim⟩ := trimPay high
  have wn : Disjoint W H := by
    have dx : Disjoint X (insert s Y) := disjoint_insert_right.mpr ⟨sx,xy⟩
    exact (disjoint_union_right.mpr ⟨(dx.mono zX ws).symm,
      disjoint_left.mpr fun _ t r => (mem_sdiff.mp r).2 t⟩).mono_right sub
  have hd : H ⊆ X ∪ C := sub.trans (union_subset_union zX Subset.rfl)
  have kh := ((sm (h.pos k)).monotone hd).trans low
  have hp : H ⊆ X ∪ insert s Y := hd.trans (union_subset_union Subset.rfl sdiff_subset)
  have ip := (p.1.first h).1.trans win
  have ih := splitSmall h.pos d shut pd (ws.trans subset_union_right) hp wn (gi.le.trans ip)
    (((sm (h.pos i)).monotone ws).trans iy) jp jw.le (gj.le.trans jh) kp kw kh
  let N := insert g (B ∪ Q)
  have un : Z ∪ C ∪ N = R.erase x := by
    have ne : g ≠ x := fun t => gx (t.symm ▸ hx)
    have ny : x ∉ Y := disjoint_left.mp xy hx
    have a := eq.2
    have a' := cq.2
    rw [← tot,erase_union_distrib,erase_eq_of_notMem ny,erase_insert_of_ne ne,← a,← a']
    ext t
    simp only [N,mem_union,mem_insert]
    tauto
  have ds : Disjoint H N := by
    have sep : Disjoint (Z ∪ C) N := disjoint_insert_right.mpr
      ⟨fun a => (mem_union.mp a).elim (fun r => gx (zX r)) (fun r => gy (cY r)),
      disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨eq.1,xy.mono zX qY⟩,
        disjoint_union_right.mpr ⟨(xy.mono bX cY).symm,cq.1⟩⟩⟩
    exact sep.mono_left sub
  have hn : H ∪ N ⊆ R.erase x := (union_subset_union sub Subset.rfl).trans un.subset
  have spare : x ∈ R \ (H ∪ N) :=
    mem_sdiff.mpr ⟨p.1.sub (mem_union_left _ hx),fun a => notMem_erase _ _ (hn a)⟩
  have value (r) : EfxTwin.V (u r) N = u r g + (EfxTwin.V (u r) B + EfxTwin.V (u r) Q) := by
    have no : g ∉ B ∪ Q := fun t => (mem_union.mp t).elim (fun a => gx (bX a)) (fun a => gy (qY a))
    rw [show N = insert g (B ∪ Q) from rfl,fullInsert _ no]
    exact congrArg (u r g + ·) ((show Split (B ∪ Q) B Q from ⟨xy.mono bX qY,rfl⟩).sum _).symm
  have ni : EfxTwin.V (u i) N ≤ F i := by
    have limit := ((sm (h.pos i)).monotone (subset_insert s Y)).trans iy
    linarith only [ih,win,sumX i,cq.sum (u i),cheap x hx,sumZ i,value i,limit,
      (sm (h.pos i)).monotone sub,gi]
  have nj : EfxTwin.V (u j) N ≤ F j := by linarith only [value j,sumW j,b,jw,gj]
  have nk : F k ≤ EfxTwin.V (u k) N := by linarith only [value k,sumW k,e,kw]
  have nk' : EfxTwin.V (u k) P ≤ EfxTwin.V (u k) N := by
    have nn : 0 ≤ EfxTwin.V (u k) B := by
      exact (show (0:ℝ) = EfxTwin.V (u k) ∅ from (sum_empty).symm).le.trans
        ((sm (h.pos k)).monotone (empty_subset B))
    linarith only [value k,sumW k,kw,ks,e,nn]
  have sh : Shared u F R H N i j k :=
    ⟨d,ds,hn.trans (erase_subset _ _),⟨x,spare⟩,
      ⟨ip.trans ih.le,pass_le (h.pos i) (ni.trans (ip.trans ih.le))⟩,
      ⟨jh,pass_le (h.pos j) (nj.trans jh)⟩,⟨nk,pass_le (h.pos k) (kh.trans nk')⟩⟩
  have zero := ((sm (h.pos j)).monotone (empty_subset T)).trans (h.below j)
  exact (h.above sh.flip).not_ge ((priceLe zero trim).trans (h.cap j))


end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_reserve_exchange {m : ℕ} {u : Rows m} {F G M : I → ℝ} {i j k : I}
    {R T X Y : Bag m} {g s : Fin m} (h : Returns u F M R T) (d : Apart i j k)
    (p : Shortest u M R X Y i j) (sp : g ∈ R \ (X ∪ Y)) (tot : insert g X ∪ Y = R)
    (accept : Pass (u j) Y (insert g X)) (cheap : ∀ x ∈ X, u i g ≤ u i x)
    (gi : G i = F i) (gj : G j = F j) (shut : ¬ OpenMarket u G (R ∪ T))
    (kx : EfxTwin.V (u k) X ≤ G k) (ky : EfxTwin.V (u k) Y < G k)
    (st : s ∈ T)
    (pref : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) (insert g (T.erase s)))
    (cost : price (u i) ∅ (insert g (T.erase s)) ≤ F i)
    (pass : Pass (u j) Y (insert g (T.erase s))) :
    EfxTwin.V (u k) (insert g (T.erase s)) < G k := by
  by_contra! kp
  let P := insert g (T.erase s)
  have dt := h.dt
  obtain ⟨gr,out⟩ := mem_sdiff.mp sp
  have gx : g ∉ X := fun e => out (mem_union_left _ e)
  have gy : g ∉ Y := fun e => out (mem_union_right _ e)
  have gt := disjoint_left.mp dt gr
  have ne : g ≠ s := fun e => gt (e.symm ▸ st)
  have sr := disjoint_left.mp dt.symm st
  have sx : s ∉ X := fun t => sr (p.1.sub (mem_union_left _ t))
  have sy : s ∉ Y := fun t => sr (p.1.sub (mem_union_right _ t))
  have shut' : ¬ OpenMarket u G (P ∪ (X ∪ insert s Y)) := by
    have eq : P ∪ (X ∪ insert s Y) = R ∪ T := by
      rw [← tot]
      ext a
      simp only [P,mem_insert,mem_erase,mem_union]
      grind
    rwa [eq]
  have pd : Disjoint P (X ∪ insert s Y) := by
    rw [show P = insert g (T.erase s) from rfl,disjoint_insert_left]
    refine ⟨fun a => (mem_union.mp a).elim gx (fun b => (mem_insert.mp b).elim ne gy),?_⟩
    rw [disjoint_union_right,disjoint_insert_right]
    exact ⟨dt.symm.mono (erase_subset _ _) (subset_union_left.trans p.1.sub),
      notMem_erase _ _,dt.symm.mono (erase_subset _ _) (subset_union_right.trans p.1.sub)⟩
  have val (r) : EfxTwin.V (u r) P + u r s ≤ F r + u r g := by
    have e : EfxTwin.V (u r) (T.erase s) + u r s = EfxTwin.V (u r) T := sum_erase_add _ _ st
    unfold P
    rw [fullInsert _ (fun t => gt (mem_erase.mp t).2)]
    linarith only [e,h.below r]
  apply mixImpossible h d p tot gx gy accept cheap sx sy shut' pd gi gj kx ky pref
    (max_le le_rfl (cost.trans gi.ge)) _ _ (val k) pass kp
  · have a : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) P := pref
    linarith only [a,val i,(p.1.first h).1]
  · rw [gj]
    exact val j
