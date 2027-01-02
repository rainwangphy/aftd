import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinCommonSeat
import AFTD.Kb.GameTheoryEconomics.EfxTwinUniversalAttachment
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivatePairs
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinSharedDeletions
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_twin_foreign_exchange

Topic: fair_division   Node: 37f15e40e609

Provenance: helper lemma. OP-7, IN-3999. Exchange for efx_twin_minimum_return. Reuse the two orderings of forceHalf from efx_twin_common_seat and the common mark exchange from efx_twin_universal_attachment.

Consider the three additive helpers under Returns at prices F and M on R,T. For distinct i,j,k choose disjoint seats X,Y above M in mutual EFX for i and j in R, first minimizing total size and then maximizing the sum of their receipts, leaving just g. Let a reserve outside R be the disjoint union of U and one good a. Both holders value the reserve at most at their respective M. The missing k values U at least as much as either seat and g at least as much as a. The modified reserve U plus g pays k at F and both holders cover all its deletions. Then R together with the original reserve admits a full EFX allocation or a partial EFX witness at F.
-/

set_option maxHeartbeats 2000000
namespace EfxSpare
open EfxTwin EfxThreeFree Finset EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F M : I → ℝ} {i j k : I}
  {R T X Y W H D P Q Z U : Bag m} {a g : Fin m}

structure ForeignDeal (W X Y Z : Bag m) : Prop where
  xy : Disjoint X Y
  xz : Disjoint X Z
  yz : Disjoint Y Z
  all : X ∪ Y ∪ Z = W

lemma ForeignDeal.swap (p : ForeignDeal W X Y Z) : ForeignDeal W Y X Z :=
  ⟨p.xy.symm,p.yz,p.xz,by rw [union_comm Y,p.all]⟩

lemma foreignStart (xy : Disjoint X Y) (gg : g ∉ X ∪ Y) (tot : insert g (X ∪ Y) = R)
    (ar : a ∉ R) (br : Disjoint R U) (ab : a ∉ U) :
    ForeignDeal (R ∪ insert a U) X (insert a Y) (insert g U) := by
  subst R
  constructor <;> simp only [disjoint_left,Finset.ext_iff,mem_union,mem_insert]
    at xy gg ar br ⊢ <;> grind

lemma foreignMiddle (xy : Disjoint X Y) (gg : g ∉ X ∪ Y) (tot : insert g (X ∪ Y) = R)
    (ar : a ∉ R) (br : Disjoint R U) (ab : a ∉ U) (cut : Split X H D) :
    ForeignDeal (R ∪ insert a U) (D ∪ Y) (insert a H) (insert g U) := by
  subst R
  constructor <;> simp only [Split,disjoint_left,Finset.ext_iff,mem_union,mem_insert]
    at xy gg ar br cut ⊢ <;> grind

lemma foreignEnd (xy : Disjoint X Y) (gg : g ∉ X ∪ Y) (tot : insert g (X ∪ Y) = R)
    (ar : a ∉ R) (br : Disjoint R U) (ab : a ∉ U) (cut : Split X H D) :
    ForeignDeal (R ∪ insert a U) (insert a H) (insert g Y) (D ∪ U) := by
  subst R
  constructor <;> simp only [Split,disjoint_left,Finset.ext_iff,mem_union,mem_insert]
    at xy gg ar br cut ⊢ <;> grind

lemma foreignIns (f : Row m) (e : a ∉ X) :
    EfxTwin.V f (insert a X) = f a + EfxTwin.V f X := by
  unfold EfxTwin.V additive_valuation
  exact sum_insert e

lemma foreignSeed (hu : ∀ r, Pos (u r)) (cl : ¬OpenMarket u F W) (d : Apart i j k)
    (p : ForeignDeal W Z Y Q) (xz : X ⊆ Z) (ix : Take u F i X Q) (jy : Take u F j Y Q)
    (kq : Take u F k Q Z) (ky : Pass (u k) Q Y) (iy : Pass (u i) X Y) :
    EfxTwin.V (u j) Y < EfxTwin.V (u j) Z := by
  by_contra! low
  exact cl (.inr ⟨i,j,k,Z,Y,Q,d,p.xy,p.xz,p.yz,p.all,
    ⟨ix.1.trans ((sm (hu i)).monotone xz),pass_shrink (hu i) iy xz Subset.rfl⟩,
    pass_shrink (hu i) ix.2 xz Subset.rfl,⟨jy.1,pass_le (hu j) low⟩,
    jy.2,kq,ky⟩)

/-- The minimal target is shared by i and j. Its complement contains
the old receipt of j, the modified reserve, and a remainder D. -/
lemma foreignRemainder (hu : ∀ r, Pos (u r)) (cl : ¬OpenMarket u F W) (d : Apart i j k)
    (p : ForeignDeal W (D ∪ Y) P Q) (dy : Disjoint D Y)
    (ip : Take u F i P Q) (jp : Take u F j P Q)
    (jy : Take u F j Y Q) (yp : Pass (u j) Y P) (kq : Take u F k Q P) :
    EfxTwin.V (u k) Q < EfxTwin.V (u k) D + EfxTwin.V (u k) Y := by
  have e : Apart j k i := ⟨d.2.2,d.1.symm,d.2.1.symm⟩
  have cc : ¬ OpenMarket u F (P ∪ (D ∪ Y ∪ Q)) := by
    rwa [← union_assoc,union_comm P,p.all]
  have pd := disjoint_union_right.mpr ⟨p.xy.symm,p.yz⟩
  have yq := p.xz.mono_left (show Y ⊆ D ∪ Y from subset_union_right)
  have t := forceHalf hu cc e pd yq (subset_union_right.trans subset_union_left)
    subset_union_right jp ip ⟨jy.1,yp⟩ jy.2 kq
  have s : Split (D ∪ Y) D Y := ⟨dy,rfl⟩
  have w : Split (D ∪ Y ∪ Q) (D ∪ Y) Q := ⟨p.xz,rfl⟩
  linarith only [t.1,w.sum (u k),s.sum (u k)]


lemma foreignPick {f : Row m} (pf : Pos f) (ax : a ∉ X)
    (lo : EfxTwin.V f X ≤ EfxTwin.V f Y)
    (pay : EfxTwin.V f Y < EfxTwin.V f (insert a X)) :
    ∃ H ⊆ X, EfxTwin.V f Y < EfxTwin.V f (insert a H) ∧ Pass f Y (insert a H) := by
  classical
  let pool := X.powerset.filter (fun U => EfxTwin.V f Y < EfxTwin.V f (insert a U))
  obtain ⟨H,mem,small⟩ := pool.exists_min_image card
    ⟨X,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,pay⟩⟩
  obtain ⟨mH,v⟩ := mem_filter.mp mem
  have hx := mem_powerset.mp mH
  have ah : a ∉ H := fun e => ax (hx e)
  refine ⟨H,hx,v,?_⟩
  intro x h
  rcases mem_insert.mp h with eq|e
  · rw [eq,erase_insert ah]
    exact ((sm pf).monotone hx).trans lo
  rw [erase_insert_of_ne (show a ≠ x from fun t => ah (t.symm ▸ e))]
  by_contra! win
  exact (card_erase_lt_of_mem e).not_ge (small (H.erase x)
    (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hx),win⟩))

/-- Trim the part that j wants from X. If the same bundle holds i's payment,
move D from X to the absent row and invoke the rejection bound twice. -/
lemma foreignCut (h : Returns u F M R T) (d : Apart i j k)
    (s : BestShort u M R X Y i j) (gg : g ∈ R \ (X ∪ Y))
    (tot : insert g (X ∪ Y) = R) (ar : a ∉ R) (br : Disjoint R U) (ab : a ∉ U)
    (cl : ¬OpenMarket u F (R ∪ insert a U))
    (ia : EfxTwin.V (u i) (insert a U) ≤ M i)
    (ja : EfxTwin.V (u j) (insert a U) ≤ M j)
    (ka : u k a ≤ u k g) (kf : F k ≤ EfxTwin.V (u k) (insert g U))
    (kx : EfxTwin.V (u k) X ≤ EfxTwin.V (u k) U)
    (ky : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) U)
    (ix : Take u F i X (insert g U)) (jy : Take u F j Y (insert g U)) :
    ∃ H ⊆ X, EfxTwin.V (u j) Y < EfxTwin.V (u j) (insert a H) ∧
      EfxTwin.V (u i) (insert a H) < EfxTwin.V (u i) X := by
  have p := s.1.1
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  have gu : g ∉ U := disjoint_left.mp br gr
  have gy : g ∉ Y := fun e => go (mem_union_right _ e)
  have xr : X ⊆ R := subset_union_left.trans p.sub
  have yr : Y ⊆ R := subset_union_right.trans p.sub
  have ax : a ∉ X := fun t => ar (xr t)
  have ku : Take u F k (insert g U) (insert a X) := by
    refine ⟨kf,pass_le (h.pos k) ?_⟩
    rw [foreignIns _ ax,foreignIns _ gu]
    linarith only [kx,ka]
  have right := (foreignStart (g:=g) p.xy.symm (by rw [union_comm];exact go)
    (by rw [union_comm];exact tot) ar br ab).swap
  have kyq : Pass (u k) (insert g U) Y := by
    apply pass_le (h.pos k)
    exact ky.trans ((sm (h.pos k)).monotone (subset_insert _ _))
  have seed := foreignSeed h.pos cl d right (subset_insert _ _) ix jy ku kyq p.ip
  have jx := (s.1.cross h d).le.trans jy.1
  obtain ⟨H,hx,pay,yp⟩ := foreignPick (h.pos j) ax jx seed
  refine ⟨H,hx,pay,?_⟩
  by_contra! win
  let D := X \ H
  have cut : Split X H D := ⟨sdiff_disjoint.symm,by
    unfold D; rw [union_comm,sdiff_union_of_subset hx]⟩
  have dx : D ⊆ X := sdiff_subset
  have ah : a ∉ H := fun z => ax (hx z)
  have ip : Take u F i (insert a H) (insert g U) :=
    ⟨ix.1.trans win, fun x e => (ix.2 x e).trans win⟩
  have jp : Take u F j (insert a H) (insert g U) :=
    ⟨jy.1.trans pay.le, fun x e => (jy.2 x e).trans pay.le⟩
  have kp : Take u F k (insert g U) (insert a H) :=
    ⟨kf,pass_shrink (h.pos k) ku.2 Subset.rfl (insert_subset_insert a hx)⟩
  have w := foreignMiddle p.xy go tot ar br ab cut
  have gain := foreignRemainder h.pos cl d w (p.xy.mono_left dx) ip jp jy yp kp
  rw [foreignIns _ gu] at gain
  have du : Split (D ∪ U) D U := ⟨br.mono_left (dx.trans xr),rfl⟩
  have kMore : EfxTwin.V (u k) (insert g U) ≤ EfxTwin.V (u k) (D ∪ U) := by
    rw [foreignIns _ gu]
    linarith only [gain,ky,du.sum (u k)]
  have ilow : EfxTwin.V (u i) (D ∪ U) ≤ EfxTwin.V (u i) X := by
    rw [foreignIns _ ah] at win
    rw [foreignIns _ ab] at ia
    linarith only [win,ia,p.ix,cut.sum (u i),du.sum (u i)]
  have jlow : EfxTwin.V (u j) (D ∪ U) ≤ EfxTwin.V (u j) Y := by
    rw [foreignIns _ ah] at pay
    rw [foreignIns _ ab] at ja
    linarith only [pay,ja,p.jy,cut.sum (u j),du.sum (u j),jx]
  have last := foreignEnd p.xy go tot ar br ab cut
  have e : Apart j k i := ⟨d.2.2,d.1.symm,d.2.1.symm⟩
  have cc : ¬ OpenMarket u F (insert a H ∪ (insert g Y ∪ (D ∪ U))) := by
    rwa [← union_assoc,last.all]
  have t := forceHalf h.pos cc e (disjoint_union_right.mpr ⟨last.xy,last.xz⟩)
    (last.yz.mono_left (subset_insert g Y)) ((subset_insert _ _).trans subset_union_left)
    subset_union_right ⟨jp.1,pass_le (h.pos j) (jlow.trans pay.le)⟩
    ⟨ip.1,pass_le (h.pos i) (ilow.trans win)⟩ ⟨jy.1,yp⟩ (pass_le (h.pos j) jlow)
    ⟨kf.trans kMore, fun x t => (kp.2 x t).trans kMore⟩
  have z : Split (insert g Y ∪ (D ∪ U)) (insert g Y) (D ∪ U) := ⟨last.yz,rfl⟩
  have add := z.sum (u k)
  rw [foreignIns _ gy] at add
  linarith only [add,t.1,du.sum (u k),gain,ky]

end EfxSpare
open EfxSpare EfxTwin EfxThreeFree Finset

theorem efx_twin_foreign_exchange {m : ℕ} {u : Rows m} {F M : I → ℝ}
    {i j k : I} {R T X Y U : Bag m} {a g : Fin m}
    (h : Returns u F M R T) (d : Apart i j k) (s : BestShort u M R X Y i j)
    (gg : g ∈ R \ (X ∪ Y)) (tot : insert g (X ∪ Y) = R)
    (ar : a ∉ R) (br : Disjoint R U) (ab : a ∉ U)
    (ia : EfxTwin.V (u i) (insert a U) ≤ M i)
    (ja : EfxTwin.V (u j) (insert a U) ≤ M j)
    (ka : u k a ≤ u k g) (kf : F k ≤ EfxTwin.V (u k) (insert g U))
    (kx : EfxTwin.V (u k) X ≤ EfxTwin.V (u k) U)
    (ky : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) U)
    (ix : Pass (u i) X (insert g U)) (jy : Pass (u j) Y (insert g U)) :
    OpenMarket u F (R ∪ insert a U) := by
  by_contra cl
  have ip : Take u F i X (insert g U) := ⟨(s.1.1.first h).1,ix⟩
  have jp : Take u F j Y (insert g U) := ⟨(s.1.1.flip.first h).1,jy⟩
  have e : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have gs : g ∈ R \ (Y ∪ X) := by rwa [union_comm]
  obtain ⟨P,px,jp',ix'⟩ := foreignCut h d s gg tot ar br ab cl ia ja ka kf kx ky ip jp
  obtain ⟨Q,qy,iq,jy'⟩ := foreignCut h e s.flip gs (by rw [union_comm];exact tot)
    ar br ab cl ja ia ka kf ky kx jp ip
  have xy := s.1.1.xy
  have sub := s.1.1.sub
  have ax : a ∉ X := fun t => ar (sub (mem_union_left _ t))
  have ay : a ∉ Y := fun t => ar (sub (mem_union_right _ t))
  obtain ⟨gain,l⟩ := crossGain _ xy px qy ax ay ix' iq
  obtain ⟨gain',l'⟩ := crossGain _ xy.symm qy px ay ax jy' jp'
  have dis : Disjoint (X \ P ∪ Q) (Y \ Q ∪ P) := by
    simp only [disjoint_left,mem_sdiff,mem_union] at xy ⊢
    have h1 := show ∀ x ∈ P, x ∈ X from fun x hx => px hx
    have h2 := show ∀ x ∈ Q, x ∈ Y from fun x hx => qy hx
    grind
  have un : X \ P ∪ Q ∪ (Y \ Q ∪ P) = X ∪ Y := by
    ext t
    simp only [mem_union,mem_sdiff]
    have a : t ∈ P → t ∈ X := fun z => px z
    have c : t ∈ Q → t ∈ Y := fun z => qy z
    tauto
  have sz := congrArg card un
  rw [card_union_of_disjoint dis,card_union_of_disjoint xy] at sz
  exact s.noGain h dis (un.subset.trans sub) sz.le gain gain'
    (l.le.trans ((s.1.flip.cross h e).le.trans ((h.cap i).trans s.1.1.ix.le)))
    (l'.le.trans ((s.1.cross h d).le.trans ((h.cap j).trans s.1.1.jy.le)))
