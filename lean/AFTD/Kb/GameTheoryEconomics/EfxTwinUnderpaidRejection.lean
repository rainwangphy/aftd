import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinDoubleReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinForeignExchange
import AFTD.Kb.GameTheoryEconomics.EfxTwinReserveExchange
import AFTD.Kb.GameTheoryEconomics.EfxTwinUniversalAttachment
import AFTD.Kb.GameTheoryEconomics.EfxTwinCommonSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxTwinExteriorSize

/-!
# efx_twin_underpaid_rejection

Topic: fair_division   Node: 1aaa90d84954

Provenance: helper lemma. OP-7, IN-3999. Necessary condition on efx_twin_underpaid_exchange after efx_twin_reserve_exchange and efx_twin_foreign_exchange. Use forceHalf on two assignments of the returned goods.

Under Returns for three helpers at F and M take a shortest pair above M maximizing the two receipts for i and j, with sole spare g and j on Y passing X plus g on deletion. For s in T put V equal to T minus s. Suppose i values V plus g at least at X and j passes it on deletion. At prices G agreeing with F for the holders, the missing k values V plus g below her G, Y at most at G and T at least at G. If no EFX completion or witness exists on R with T at G, j values s above g and there is a partition of X into Z and nonempty D such that j prefers Z plus s to Y but covers all deletions of it from Y. For every such partition the following implications hold. If Z plus s pays k at G, i prefers some deletion of D together with Y to V plus g. If Z plus s pays k at M, or pays her at G and covers the deletions of D together with V, i also prefers some deletion of Y plus g to D together with V.
-/

set_option maxHeartbeats 2000000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {R T X Y P Q U D H W S : Bag m} {F G M : I → ℝ}
  {i j k : I} {g s : Fin m}

lemma lowCheap {b : Fin m} {f : Row m} (bd : b ∉ D)
    (cheap : ∀ x ∈ D, f b ≤ f x) (low : EfxTwin.V f D ≤ EfxTwin.V f P) :
    Pass f P (insert b D) := by
  intro x hx
  rcases mem_insert.mp hx with eq|e
  · rwa [eq,erase_insert bd]
  have xb : x ≠ b := fun h => bd (h ▸ e)
  have xx : EfxTwin.V f D = f x + EfxTwin.V f (D.erase x) := by
    rw [← foreignIns f (show x ∉ D.erase x from notMem_erase _ _),insert_erase e]
  rw [erase_insert_of_ne xb.symm,foreignIns f (show b ∉ D.erase x from fun h => bd (mem_erase.mp h).2)]
  exact (add_le_add (cheap _ e) (le_refl _)).trans (xx.ge.trans low)

lemma foreignReject (hu : ∀ r, Pos (u r)) (no : ¬ OpenMarket u G W) (d : Apart i j k)
    (q : ForeignDeal W S H P) (sub : Y ⊆ S)
    (jj : Take u G j Y H) (beats : EfxTwin.V (u j) Y ≤ EfxTwin.V (u j) H)
    (pass : Pass (u j) Y P) (kk : Take u G k H P)
    (ii : Take u G i P H) : ¬ Pass (u i) P S := by
  have cc : ¬ OpenMarket u G (H ∪ (S ∪ P)) := by
    rwa [← union_assoc,union_comm H,q.all]
  have hd := disjoint_union_right.mpr ⟨q.xy.symm,q.yz⟩
  have e : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have t := forceHalf hu cc e hd (q.xz.mono_left sub)
    (sub.trans subset_union_left) subset_union_right
    ⟨jj.1.trans beats,fun x e => (pass x e).trans beats⟩ kk jj pass ii
  have diff : (S ∪ P) \ P = S := by
    ext x
    have imp : x ∈ S → x ∉ P := fun h => disjoint_left.mp q.xz h
    simp only [mem_sdiff,mem_union]
    tauto
  have r := t.2.2.2
  rwa [diff] at r

lemma lowBlocks (h : Returns u F M R T) (d : Apart i j k)
    (p : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y))
    (tot : insert g (X ∪ Y) = R) (acc : Pass (u j) Y (insert g X))
    (st : s ∈ T) (gi : G i = F i) (gj : G j = F j)
    (closed : ¬ OpenMarket u G (R ∪ T))
    (ky : EfxTwin.V (u k) Y ≤ G k) (kt : G k ≤ EfxTwin.V (u k) T)
    (ix : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) (insert g (T.erase s)))
    (jy : Pass (u j) Y (insert g (T.erase s)))
    (kp : EfxTwin.V (u k) (insert g (T.erase s)) < G k) :
    ¬ Pass (u j) Y (insert s X) ∧ Pass (u i) (insert g (T.erase s)) (insert s X) := by
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  have sr := disjoint_left.mp h.dt.symm st
  have sx : s ∉ X := fun e => sr (p.1.1.sub (mem_union_left _ e))
  have gv : g ∉ T.erase s := fun e => disjoint_left.mp h.dt gr (mem_erase.mp e).2
  have eq (r : I) : EfxTwin.V (u r) (insert g (T.erase s)) + u r s =
      EfxTwin.V (u r) T + u r g := by
    rw [foreignIns _ gv]
    have sh : EfxTwin.V (u r) (T.erase s) + u r s = EfxTwin.V (u r) T := sum_erase_add _ _ st
    linarith only [sh]
  have ix0 := (p.1.1.first h).1
  have isg : u i s ≤ u i g := by linarith only [eq i,ix0,ix,h.below i]
  have kp' : G k ≤ EfxTwin.V (u k) (insert s X) := by
    rw [foreignIns _ sx]
    linarith only [eq k,kt,kp,p.sparePeak h d gg tot acc,h.cap k,kt.trans (h.below k)]
  have pp : Pass (u i) (insert g (T.erase s)) (insert s X) := lowCheap sx
    (fun x e => isg.trans (p.cheaper h gg acc x e)) ix
  refine ⟨?_,pp⟩
  intro ok
  have q := (foreignStart (g:=g) p.1.1.xy.symm (by rw [union_comm]; exact go)
    (by rw [union_comm];exact tot) sr (h.dt.mono_right (erase_subset s T)) (notMem_erase s T)).swap
  rw [insert_erase st] at q
  exact closed (.inr ⟨k,j,i,_,_,_,⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩,q.xy,q.xz,q.yz,q.all,
    ⟨kp',pass_le (h.pos k) (ky.trans kp')⟩,pass_le (h.pos k) (kp.le.trans kp'),
    ⟨gj.le.trans (p.1.1.flip.first h).1,ok⟩,jy,⟨gi.le.trans (ix0.trans ix),pp⟩,
    fun x e => (p.1.1.ip x e).trans ix⟩)

end EfxSpare
open EfxSpare Finset EfxTwin EfxThreeFree

theorem efx_twin_underpaid_rejection {m : ℕ} {u : Rows m} {F G M : I → ℝ} {i j k : I}
    {R T X Y : Bag m} {g s : Fin m}
    (h : Returns u F M R T) (d : Apart i j k)
    (p : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y))
    (tot : insert g (X ∪ Y) = R) (acc : Pass (u j) Y (insert g X))
    (st : s ∈ T) (gi : G i = F i) (gj : G j = F j)
    (closed : ¬ OpenMarket u G (R ∪ T))
    (ky : EfxTwin.V (u k) Y ≤ G k) (kt : G k ≤ EfxTwin.V (u k) T)
    (ix : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) (insert g (T.erase s)))
    (jy : Pass (u j) Y (insert g (T.erase s)))
    (kp : EfxTwin.V (u k) (insert g (T.erase s)) < G k) :
    u j g < u j s ∧
    (∃ Z D, Split X Z D ∧ D.Nonempty ∧
      EfxTwin.V (u j) Y < EfxTwin.V (u j) (insert s Z) ∧ Pass (u j) Y (insert s Z)) ∧
    ∀ Z D, Split X Z D → D.Nonempty →
      EfxTwin.V (u j) Y < EfxTwin.V (u j) (insert s Z) → Pass (u j) Y (insert s Z) →
      (G k ≤ EfxTwin.V (u k) (insert s Z) →
        ¬ Pass (u i) (insert g (T.erase s)) (D ∪ Y)) ∧
      (M k ≤ EfxTwin.V (u k) (insert s Z) ∨
        Take u G k (insert s Z) (D ∪ T.erase s) →
        ¬ Pass (u i) (D ∪ T.erase s) (insert g Y)) := by
  have w := p.1.1
  obtain ⟨no,px⟩ := lowBlocks h d p gg tot acc st gi gj closed ky kt ix jy kp
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  have sr := disjoint_left.mp h.dt.symm st
  have sx : s ∉ X := fun e => sr (w.sub (mem_union_left _ e))
  have gx : g ∉ X := fun e => go (mem_union_left _ e)
  have gv : g ∉ T.erase s := fun e => disjoint_left.mp h.dt gr (mem_erase.mp e).2
  have jx := (p.1.cross h d).le.trans (w.flip.first h).1
  obtain ⟨x,hx,big⟩ := markSide no sx jx
  have small := acc x (mem_insert_of_mem hx)
  have ne : g ≠ x := fun e => gx (e.symm ▸ hx)
  rw [erase_insert_of_ne ne,foreignIns _ (fun e => gx (mem_erase.mp e).2)] at small
  have gs : u j g < u j s := by linarith only [small,big]
  refine ⟨gs,?_,?_⟩
  · have xs := erase_subset x X
    have improve : EfxTwin.V (u j) Y < EfxTwin.V (u j) (insert s (X.erase x)) := by
      rw [foreignIns _ (fun e => sx (xs e)),add_comm]
      exact big
    obtain ⟨Z,zx,jwin,jpass⟩ := foreignPick (h.pos j) (fun e => sx (xs e))
      (((sm (h.pos j)).monotone xs).trans jx) improve
    have sub := zx.trans xs
    let D := X \ Z
    have cut : Split X Z D := ⟨sdiff_disjoint.symm,by
      unfold D; rw [union_comm,sdiff_union_of_subset sub]⟩
    have xd : x ∈ D := mem_sdiff.mpr ⟨hx,fun e => notMem_erase x X (zx e)⟩
    exact ⟨Z,D,cut,⟨x,xd⟩,jwin,jpass⟩
  intro Z D cut dn jwin jpass
  have sub : Z ⊆ X := subset_union_left.trans cut.2.subset
  have dx : D ⊆ X := subset_union_right.trans cut.2.subset
  have sz : s ∉ Z := fun e => sx (sub e)
  obtain ⟨v,vd⟩ := dn
  constructor
  · intro kw
    have deal := foreignMiddle w.xy go tot sr (h.dt.mono_right (erase_subset s T)) (notMem_erase s T) cut
    rw [insert_erase st] at deal
    exact foreignReject h.pos closed d deal subset_union_right
      ⟨gj.le.trans (w.flip.first h).1,jpass⟩ jwin.le jy
      ⟨kw,pass_le (h.pos k) (kp.le.trans kw)⟩
      ⟨gi.le.trans ((w.first h).1.trans ix),
        pass_shrink (h.pos i) px Subset.rfl (insert_subset_insert s sub)⟩
  intro kw
  have deal := (foreignEnd w.xy go tot sr (h.dt.mono_right (erase_subset s T)) (notMem_erase s T) cut).swap
  rw [insert_erase st] at deal
  have du : Split (D ∪ T.erase s) D (T.erase s) :=
    ⟨h.dt.mono (dx.trans (subset_union_left.trans w.sub)) (erase_subset _ _),rfl⟩
  have comp (r : I) : EfxTwin.V (u r) (insert s Z) + EfxTwin.V (u r) (D ∪ T.erase s) =
      EfxTwin.V (u r) X + EfxTwin.V (u r) T := by
    have sv : EfxTwin.V (u r) (T.erase s) + u r s = EfxTwin.V (u r) T := sum_erase_add _ _ st
    rw [foreignIns _ sz]
    linarith only [du.sum (u r),cut.sum (u r),sv]
  have inc : EfxTwin.V (u i) (insert g (T.erase s)) ≤ EfxTwin.V (u i) (D ∪ T.erase s) := by
    rw [foreignIns _ gv,← du.sum]
    exact add_le_add ((p.cheaper h gg acc v (dx vd)).trans (incOne (h.pos i) vd)) le_rfl
  have jlo : EfxTwin.V (u j) (D ∪ T.erase s) ≤ EfxTwin.V (u j) Y := by
    linarith only [comp j,jx,jwin,(w.flip.first h).1,h.below j]
  have kh : Take u G k (insert s Z) (D ∪ T.erase s) := by
    rcases kw with kw|paid
    · refine ⟨kt.trans ((h.below k).trans ((h.cap k).trans kw)),pass_le (h.pos k) ?_⟩
      linarith only [comp k,kw,h.cap k,h.below k,(p.1.missing h d).1]
    exact paid
  exact foreignReject h.pos closed d deal (subset_insert _ _)
    ⟨gj.le.trans (w.flip.first h).1,jpass⟩ jwin.le (pass_le (h.pos j) jlo)
    kh
    ⟨gi.le.trans (((w.first h).1.trans ix).trans inc),
      fun a e => (pass_shrink (h.pos i) px Subset.rfl (insert_subset_insert s sub) a e).trans inc⟩
