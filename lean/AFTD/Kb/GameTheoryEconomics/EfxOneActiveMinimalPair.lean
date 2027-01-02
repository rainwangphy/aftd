import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMustSplit
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_one_active_minimal_pair

Topic: fair_division   Node: 5b2ae67f1212

Provenance: helper lemma. OP-7, IN-3918. Helper for efx_one_active_completion. Combine the omission test with the shared seat method of arXiv:2612.45371 Lemmas C.9, C.14 and C.16. A direct choice after a balanced cut gives the outside bounds without the envy graph analysis.

Let R,T be disjoint sets of goods with T nonempty. Three helpers a,b,c have positive additive values with distinct subset sums in each row. The prescribed floors exceed the values of T to a and b and equal the value of T to c. No floor is attained by any subset of R for that row. Helpers a,b can divide R in mutual EFX strictly above their floors. In every such division by any two helpers the missing helper values an occupied deletion strictly above her floor. Whenever any two helpers receive disjoint parts of R in mutual EFX meeting their floors, for every unused good g of R at least one helper fails a deletion test against T with g added. There is a mutual EFX allocation to a,b on R reaching both floors with exactly one outside good unused. Moreover, suppose there is no complete EFX division of R and T meeting the floors and no EFX witness at those floors, even partial. A witness requires a helper to weakly prefer her bundle to a second one that itself meets her floor and covers all one-good deletions of the third. Suppose also that there is no partial EFX allocation at the floors in which c gets T itself. Then in every such one-spare division by a,b each holder values the other seat below her floor, and every deletion of her own seat falls below her floor. Furthermore, after possibly interchanging a,b, write X,Y for their seats and g for the spare. Helper c values some deletion of X above both T and Y in full. Helper b strongly envies T with g added. In the set of all goods of R and T outside X, the value to a is less than twice her floor, the value to c is less than twice her greatest deletion value of X, and the value to b exceeds twice her payment at Y. Finally one of a,c, called i, can take a proper subset H of Y plus g including g against X, and the other j can take X against H. Here b values H below her floor and i strictly prefers H to Y. For each p of Y omitted from H, i values T with p added below the larger of her floor and the highest deletion price of X, whereas j at X strongly envies T with p added.
-/

set_option maxHeartbeats 1100000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {D M X Y Z P Q R T : Bag m} {i j k : I}

noncomputable def rate (u : Rows m) (F : I → ℝ) (i : I) (X : Bag m) :=
  max (F i) (price (u i) ∅ X)

lemma canPay (hu : ∀ r, Pos (u r)) :
    Take u F i P X ↔ rate u F i X ≤ EfxTwin.V (u i) P := by
  constructor
  · rintro ⟨l,h⟩
    exact max_le l (priceLe ((sm (hu i)).monotone (empty_subset _)) h)
  intro h
  exact ⟨(le_max_left _ _).trans h,fun _ ht => (erasePrice ht).trans ((le_max_right _ _).trans h)⟩

/-- At least one side is light at a restricted maximin cut.
A better light piece from the other side would raise the minimum. -/
lemma lightRight (hu : ∀ r, Pos (u r)) (nw : ¬ Witness u F (X ∪ D))
    (d : Apart i j k) (xd : Disjoint X D) (s : Split D P Q)
    (ix : F i ≤ EfxTwin.V (u i) X) (jx : F j ≤ EfxTwin.V (u j) X)
    (kp : Take u F k P X) (p : Light u i j X P)
    (opt : ∀ A B, Split D A B → Light u i j X A →
      min (EfxTwin.V (u k) A) (EfxTwin.V (u k) B) ≤ EfxTwin.V (u k) P) :
    Light u i j X Q ∧ Pass (u k) P Q := by
  have best (H : Bag m) (hq : H ⊂ Q) (hl : Light u i j X H) : EfxTwin.V (u k) H ≤ EfxTwin.V (u k) P := by
    let B := D \ H
    have cut : Split D H B := by
      have hsub : H ⊆ D := hq.1.trans (by rw [← s.2]; exact subset_union_right)
      simp only [B,Split,disjoint_left,Finset.ext_iff,mem_union,mem_sdiff,subset_iff] at hsub ⊢
      grind
    have sub : P ⊂ B := by
      refine ⟨subset_sdiff.mpr ⟨by rw [← s.2]; exact subset_union_left,
        s.1.mono_right hq.1⟩,?_⟩
      obtain ⟨g,hg,no⟩ := exists_of_ssubset hq
      intro le
      have gD : g ∈ D := by rw [← s.2]; exact mem_union_right P hg
      exact disjoint_left.mp s.1 (le (mem_sdiff.mpr ⟨gD,no⟩)) hg
    exact (min_le_iff.mp (opt H B cut hl)).resolve_right (sm (hu k) sub).not_ge
  have lq : Light u i j X Q := by
    by_contra bad
    have pp : P ⊆ D := by rw [← s.2]; exact subset_union_left
    have qq : Q ⊆ D := by rw [← s.2]; exact subset_union_right
    exact bad (compareLight hu nw d (xd.mono_right pp) (xd.mono_right qq) s.1
      subset_union_left (pp.trans subset_union_right) (qq.trans subset_union_right)
      ⟨ix,p.1⟩ ⟨jx,p.2⟩ kp (fun H hq hl => best H
        (Finset.ssubset_iff_subset_ne.mpr ⟨hq,fun eq => bad (eq ▸ hl)⟩) hl)).1
  refine ⟨lq,fun t ht => best _ (erase_ssubset ht) ?_⟩
  exact ⟨pass_shrink (hu i) lq.1 Subset.rfl (erase_subset _ _),
    pass_shrink (hu j) lq.2 Subset.rfl (erase_subset _ _)⟩

lemma keepCut (hu : ∀ r, Pos (u r)) (nw : ¬ Witness u F (X ∪ D))
    (d : Apart i j k) (xd : Disjoint X D) (s : Split D Y Z)
    (ix : Take u F i X Y) (jx : Take u F j X Y)
    (ky : Take u F k Y X) (high : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) Z) :
    ∃ P Q, Split D P Q ∧ Light u i j X P ∧ Light u i j X Q ∧
      Take u F k P X ∧ Take u F k Q X ∧ Pass (u k) P Q ∧ Pass (u k) Q P := by
  classical
  let pass := fun z : Bag m × Bag m => Split D z.1 z.2 ∧ Light u i j X z.1
  let pay := fun z : Bag m × Bag m => min (EfxTwin.V (u k) z.1) (EfxTwin.V (u k) z.2)
  obtain ⟨⟨P,Q⟩,hm,best⟩ := (univ.filter pass).exists_max_image pay
    ⟨(Y,Z),mem_filter.mpr ⟨mem_univ _,s,ix.2,jx.2⟩⟩
  obtain ⟨t,p⟩ := (show Split D P Q ∧ Light u i j X P from (mem_filter.mp hm).2)
  have top (A B) (cut : Split D A B) (l : Light u i j X A) :
      min (EfxTwin.V (u k) A) (EfxTwin.V (u k) B) ≤ min (EfxTwin.V (u k) P) (EfxTwin.V (u k) Q) :=
    best (A,B) (mem_filter.mpr ⟨mem_univ _,cut,l⟩)
  have h := (le_min le_rfl high).trans (top _ _ s ⟨ix.2,jx.2⟩)
  have kp := (canPay hu).mpr (((canPay hu).mp ky).trans (le_min_iff.mp h).1)
  have kq := (canPay hu).mpr (((canPay hu).mp ky).trans (le_min_iff.mp h).2)
  obtain ⟨l,q⟩ := lightRight hu nw d xd t ix.1 jx.1 kp p
    (fun _ _ r b => (top _ _ r b).trans (min_le_left _ _))
  exact ⟨P,Q,t,p,l,kp,kq,q,(lightRight hu nw d xd t.rev ix.1 jx.1 kq l
    (fun _ _ r b => (top _ _ r b).trans (min_le_right _ _))).2⟩

lemma cutterBound (hu : ∀ r, Pos (u r)) (nw : ¬ Witness u F (X ∪ D))
    (nc : ¬ Complete u F (X ∪ D)) (d : Apart i j k) (xd : Disjoint X D)
    (s : Split D Y Z) (ix : Take u F i X Y) (jx : Take u F j X Y)
    (ky : Take u F k Y X) (high : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) Z) :
    EfxTwin.V (u i) D < 2 * rate u F i X := by
  obtain ⟨P,Q,t,p,q,kp,kq,pq,qp⟩ := keepCut hu nw d xd s ix jx ky high
  have xp : Disjoint X P := xd.mono_right (by rw [← t.2]; exact subset_union_left)
  have xq : Disjoint X Q := xd.mono_right (by rw [← t.2]; exact subset_union_right)
  by_contra! no
  have sum := t.sum (u i)
  have dk : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  apply nc
  rcases le_total (EfxTwin.V (u i) Q) (EfxTwin.V (u i) P) with h|h
  · have ip : Take u F i P X := (canPay hu).mpr (by linarith only [sum,h,no])
    exact ⟨j,i,k,X,P,Q,dk,xp,xq,t.1,by rw [union_assoc,t.2],
      ⟨jx.1,p.2⟩,q.2,ip,pass_le (hu i) h,kq,qp⟩
  have iq : Take u F i Q X := (canPay hu).mpr (by linarith only [sum,h,no])
  exact ⟨j,i,k,X,Q,P,dk,xq,xp,t.1.symm,by rw [union_assoc,t.rev.2],
    ⟨jx.1,q.2⟩,p.2,iq,pass_le (hu i) h,kp,pq⟩
end EfxSpare

namespace EfxSpare
open EfxTwin EfxThreeFree Finset EfxTwoSpare

/-- The forced rejection in arXiv:2612.45371, Lemma C.9(i). -/
lemma lone {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y : Bag m} {i j k : I} {g : Fin m}
    (hu : ∀ r, Pos (u r)) (dt : Disjoint R T) (nw : ¬ Witness u F (R ∪ T))
    (om : Omit u F R T) (d : Apart i j k) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (gg : g ∈ R \ (X ∪ Y)) (ix : Take u F i X Y) (jx : Take u F j X Y)
    (ky : Take u F k Y X) : ¬ Pass (u k) Y (insert g T) := by
  intro pass
  have dark : ¬ Light u i j X (insert g T) :=
    fun l => om i k X Y g d.2.1 xy s gg ix ky l.1 pass
  have top (D : Bag m) (sd : D ⊆ insert g T) (l : Light u i j X D) :
      EfxTwin.V (u k) D ≤ EfxTwin.V (u k) Y := by
    have strict : D ⊂ insert g T :=
      ⟨sd,fun r => dark ((Subset.antisymm sd r) ▸ l)⟩
    obtain ⟨x,hx,nx⟩ := exists_of_ssubset strict
    have cut : D ⊆ (insert g T).erase x := subset_erase.mpr ⟨sd,nx⟩
    exact ((sm (hu k)).monotone cut).trans (pass x hx)
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  have xr : X ⊆ R := (show X ⊆ X ∪ Y from subset_union_left).trans s
  have yr : Y ⊆ R := (show Y ⊆ X ∪ Y from subset_union_right).trans s
  have xz : Disjoint X (insert g T) :=
    disjoint_insert_right.mpr ⟨fun h => go (mem_union_left _ h),dt.mono_left xr⟩
  have yz : Disjoint Y (insert g T) :=
    disjoint_insert_right.mpr ⟨fun h => go (mem_union_right _ h),dt.mono_left yr⟩
  have zm : insert g T ⊆ R ∪ T := insert_subset (mem_union_left _ gr) subset_union_right
  exact dark (compareLight hu nw d xy xz yz (xr.trans subset_union_left)
    (yr.trans subset_union_left) zm ix jx ky top).1

end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {D M X Y Z P Q R T : Bag m} {i j k : I} {g : Fin m}

def RestAt (u : Rows m) (F : I → ℝ) (R T : Bag m) (a b c : I) :=
  ∃ X Y : Bag m, Disjoint X Y ∧ X ∪ Y ⊆ R ∧ Take u F a X Y ∧ Take u F b Y X ∧
    Pass (u c) T X ∧ Pass (u c) T Y

lemma sharedBound (hu : ∀ r, Pos (u r)) (dt : Disjoint R T)
    (nw : ¬ Witness u F (R ∪ T)) (nc : ¬ Complete u F (R ∪ T))
    (om : Omit u F R T) (d : Apart i j k)
    (xy : Disjoint X Y) (s : X ∪ Y ⊆ R) (gg : g ∈ R \ (X ∪ Y))
    (ix : Take u F i X Y) (jx : Take u F j X Y) (ky : Take u F k Y X) :
    EfxTwin.V (u i) ((R ∪ T) \ X) < 2 * rate u F i X ∧
    2 * rate u F k X < EfxTwin.V (u k) ((R ∪ T) \ X) := by
  let D := (R ∪ T) \ X
  have yd : Y ⊆ D := subset_sdiff.mpr
    ⟨(subset_union_right.trans s).trans subset_union_left,xy.symm⟩
  have split : Split D Y (D \ Y) :=
    ⟨disjoint_sdiff_self_right,union_sdiff_of_subset yd⟩
  have ins : insert g T ⊆ D \ Y := by
    simp only [D,subset_iff,mem_sdiff,mem_insert,mem_union,disjoint_left] at s gg dt ⊢
    grind
  have more : EfxTwin.V (u k) Y < EfxTwin.V (u k) (D \ Y) := by
    by_contra! no
    exact lone hu dt nw om d xy s gg ix jx ky (pass_shrink (hu k)
      (pass_le (hu k) no) Subset.rfl ins)
  have all : X ∪ D = R ∪ T :=
    union_sdiff_of_subset ((subset_union_left.trans s).trans subset_union_left)
  rw [← all] at nw nc
  have lt := cutterBound hu nw nc d disjoint_sdiff_self_right split ix jx ky more.le
  refine ⟨lt,?_⟩
  change _ < EfxTwin.V (u k) D
  rw [← split.sum]
  have r := (canPay hu).mp ky
  linarith only [r,more]

end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y H : Bag m} {i j k : I} {g : Fin m}

def Trade (u : Rows m) (F : I → ℝ) (_R T X Y : Bag m) (i j k : I) (g : Fin m) :=
  ∃ H : Bag m, H ⊂ insert g Y ∧ g ∈ H ∧
    EfxTwin.V (u k) H < F k ∧ EfxTwin.V (u i) Y < EfxTwin.V (u i) H ∧
    Take u F i H X ∧ Take u F j X H ∧
    ∀ p ∈ Y \ H, EfxTwin.V (u i) (insert p T) < rate u F i X ∧ ¬ Pass (u j) X (insert p T)

lemma offer (hu : ∀ r, Pos (u r)) (dt : Disjoint R T)
    (om : Omit u F R T) (d : Apart i j k)
    (xy : Disjoint X Y) (s : X ∪ Y ⊆ R) (e : R \ (X ∪ Y) = {g})
    (small : EfxTwin.V (u i) Y < rate u F i X)
    (low : EfxTwin.V (u i) ((R ∪ T) \ X) < 2 * rate u F i X)
    (hs : H ⊂ R \ X) (poor : EfxTwin.V (u k) H < F k)
    (ih : Take u F i H X) (jx : Take u F j X H) :
    Trade u F R T X Y i j k g := by
  have amt := (canPay hu).mp ih
  have gt := small.trans_le amt
  have eq : R \ X = insert g Y := by
    simp only [disjoint_left,subset_iff,Finset.ext_iff,mem_sdiff,mem_union,mem_singleton,
      mem_insert] at e xy s ⊢
    grind
  have sub := subset_sdiff.mp hs.1
  rw [eq] at hs
  have gin : g ∈ H := by
    by_contra no
    exact gt.not_ge ((sm (hu i)).monotone (show H ⊆ Y from
      fun z hz => (mem_insert.mp (hs.1 hz)).resolve_left (fun f => no (f ▸ hz))))
  refine ⟨H,hs,gin,poor,gt,ih,jx,?_⟩
  intro p hp
  obtain ⟨py,ph⟩ := mem_sdiff.mp hp
  have pr := s (mem_union_right X py)
  have px := disjoint_left.mp xy.symm py
  have xp := dt.mono_left (show X ⊆ R from subset_union_left.trans s)
  have dis : Disjoint H (insert p T) :=
    disjoint_insert_right.mpr ⟨ph,dt.mono_left sub.1⟩
  have sub2 : H ∪ insert p T ⊆ (R ∪ T) \ X :=
    subset_sdiff.mpr ⟨union_subset (sub.1.trans subset_union_left)
      (insert_subset (mem_union_left _ pr) subset_union_right),
      disjoint_union_left.mpr ⟨sub.2,disjoint_insert_left.mpr ⟨px,xp.symm⟩⟩⟩
  have bound := ((sm (hu i)).monotone sub2).trans_lt low
  have add := (show Split (H ∪ insert p T) H (insert p T) from ⟨dis,rfl⟩).sum (u i)
  have lt : EfxTwin.V (u i) (insert p T) < rate u F i X := by linarith only [amt,bound,add]
  exact ⟨lt,fun pass => om i j H X p d.1 sub.2 (union_subset sub.1 (subset_union_left.trans s))
    (mem_sdiff.mpr ⟨pr,fun r => (mem_union.mp r).elim ph px⟩) ih jx
    (pass_le (hu i) (lt.le.trans amt)) pass⟩

end EfxSpare

namespace EfxSpare
open Finset EfxTwin EfxThreeFree EfxTwoSpare
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {D M X Y Z P Q R T : Bag m} {i j k : I} {g : Fin m}
/-- Find a minimal competitor on the remaining goods. If the lone taker could
also meet the floor with the fixed seat, the outside bounds would conflict. -/
lemma fixedSeat (hu : ∀ r, Pos (u r)) (dt : Disjoint R T)
    (nw : ¬ Witness u F (R ∪ T)) (nc : ¬ Complete u F (R ∪ T))
    (om : Omit u F R T) (d : Apart i j k)
    (xy : Disjoint X Y) (s : X ∪ Y ⊆ R) (gg : g ∈ R \ (X ∪ Y))
    (ix : Take u F i X Y) (jx : Take u F j X Y) (ky : Take u F k Y X)
    (e : R \ (X ∪ Y) = {g})
    (sy : EfxTwin.V (u i) Y < rate u F i X) (ty : EfxTwin.V (u j) Y < rate u F j X)
    (p : Fin m) (hp : p ∈ R \ X) (pay : rate u F i X ≤ EfxTwin.V (u i) ((R \ X).erase p)) :
    EfxTwin.V (u k) X < F k ∧
      (Trade u F R T X Y i j k g ∨ Trade u F R T X Y j i k g) := by
  classical
  let test := fun H => Take u F i H X ∨ Take u F j H X
  obtain ⟨H,hm,best⟩ := (((R \ X).erase p).powerset.filter test).exists_min_image card
    ⟨(R \ X).erase p,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,.inl ((canPay hu).mpr pay)⟩⟩
  obtain ⟨hs,win⟩ := mem_filter.mp hm
  have he := mem_powerset.mp hs
  have sub := (subset_sdiff.mp (he.trans (erase_subset p _)))
  have xh := sub.2.symm
  have xr : X ⊆ R := subset_union_left.trans s
  have tot := union_subset xr sub.1
  have pp : p ∈ R \ (X ∪ H) := by
    obtain ⟨pr,px⟩ := mem_sdiff.mp hp
    exact mem_sdiff.mpr ⟨pr,fun l => (mem_union.mp l).elim px (fun z => (mem_erase.mp (he z)).1 rfl)⟩
  have small (t) (ht : t ∈ H) : ¬ test (H.erase t) := fun good =>
    (card_erase_lt_of_mem ht).not_ge (best _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans he),good⟩))
  have self (r) (l : F r ≤ EfxTwin.V (u r) X) : rate u F r X ≤ EfxTwin.V (u r) X :=
    (canPay hu).mp ⟨l,pass_le (hu r) le_rfl⟩
  have ih : Take u F i X H := ⟨ix.1,fun t ht => le_of_not_gt fun bad =>
    small t ht (.inl ((canPay hu).mpr ((self i ix.1).trans bad.le)))⟩
  have jh : Take u F j X H := ⟨jx.1,fun t ht => le_of_not_gt fun bad =>
    small t ht (.inr ((canPay hu).mpr ((self j jx.1).trans bad.le)))⟩
  have no : ¬ Take u F k H X := fun usable =>
    EfxOneSpare.oneSpare hu dt nw om (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩)
      xh tot pp ih usable (.inl jh) (.inr jh) win
  have lo := lt_of_not_ge (fun l => no ((canPay hu).mpr l))
  have ⟨bi,old⟩ := sharedBound hu dt nw nc om d xy s gg ix jx ky
  have low : EfxTwin.V (u k) X < F k := by
    by_contra! kx
    have kh : Take u F k X H := ⟨kx,pass_le (hu k) (lo.le.trans (self k kx))⟩
    rcases win with w|w
    · exact old.not_ge (sharedBound hu dt nw nc om (show Apart k j i from
        ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩) xh tot pp kh jh w).1.le
    exact old.not_ge (sharedBound hu dt nw nc om (show Apart k i j from
      ⟨d.2.1.symm,d.2.2.symm,d.1⟩) xh tot pp kh ih w).1.le
  have poor : EfxTwin.V (u k) H < F k := lo.trans_le (max_le le_rfl
    (priceLe (((sm (hu k)).monotone (empty_subset X)).trans low.le)
      (fun t _ => ((sm (hu k)).monotone (erase_subset t X)).trans low.le)))
  have strict : H ⊂ R \ X := ⟨he.trans (erase_subset _ _),fun l => (mem_erase.mp (he (l hp))).1 rfl⟩
  refine ⟨low,?_⟩
  rcases win with w|w
  · exact .inl (offer hu dt om d xy s e sy bi strict poor w jh)
  have d' : Apart j i k := ⟨d.1.symm,d.2.2,d.2.1⟩
  have bj := (sharedBound hu dt nw nc om d' xy s gg jx ix ky).1
  exact .inr (offer hu dt om d' xy s e ty bj strict poor w ih)

end EfxSpare

namespace EfxSpare
open EfxTwin EfxThreeFree Finset
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T P Q : Bag m} {a b c i j : I}

private def ShortPair (u : Rows m) (F : I → ℝ) (R : Bag m) (i j : I) :=
  ∃ (X Y : Bag m) (g : Fin m), Disjoint X Y ∧ X ∪ Y ⊆ R ∧
    R \ (X ∪ Y) = {g} ∧ Take u F i X Y ∧ Take u F j Y X

private lemma shortRev (s : ShortPair u F R i j) : ShortPair u F R j i := by
  obtain ⟨X,Y,g,xy,sub,sp,x,y⟩ := s
  rw [union_comm] at sub sp
  exact ⟨Y,X,g,xy.symm,sub,sp,y,x⟩

private lemma shortDrop (pj : Pos (u j)) (s : Split R P Q)
    (x : ∃ p ∈ P, Take u F i (P.erase p) Q) (y : Take u F j Q P) :
    ShortPair u F R i j := by
  obtain ⟨p,hp,ix⟩ := x
  obtain ⟨xy,sub,sp⟩ := eraseSplit s hp
  exact ⟨_,_,p,xy,sub,sp,ix, y.1,pass_shrink pj y.2 Subset.rfl (erase_subset p P)⟩

private lemma shortFav (pi : Pos (u i)) (zero : EfxTwin.V (u i) ∅ ≤ F i)
    (hi : F i < score (u i) P Q)
    (left : price (u i) ∅ Q ≤ price (u i) ∅ P) :
    F i < EfxTwin.V (u i) P ∧ Pass (u i) P Q ∧ ∃ p ∈ P, Take u F i (P.erase p) Q := by
  rw [score, max_eq_left left] at hi
  obtain ⟨r,hr,mr⟩ := lt_price zero hi
  obtain ⟨p,hp,mp⟩ := P.exists_max_image (fun z => EfxTwin.V (u i) (P.erase z)) ⟨r,hr⟩
  have pay := mr.trans_le (mp r hr)
  have bound : price (u i) ∅ P ≤ EfxTwin.V (u i) (P.erase p) :=
    priceLe (zero.trans pay.le) mp
  have accept : Pass (u i) (P.erase p) Q :=
    fun z hz => (erasePrice hz).trans (left.trans bound)
  exact ⟨pay.trans_le ((sm pi).monotone (erase_subset p P)),
    pass_shrink pi accept (erase_subset p P) Subset.rfl, p,hp,pay.le,accept⟩

private lemma shortenLeft (h : ActiveData u F R T a b c) (d : Apart i j c)
    (s : Support u R F i j P Q) (left : price (u c) ∅ Q ≤ price (u c) ∅ P) :
    ShortPair u F R i j := by
  have zero (k : I) := ((sm (h.pos k)).monotone (empty_subset T)).trans (h.higher k)
  obtain ⟨cp,cq,_⟩ := shortFav (h.pos c) (zero c) (h.block i j c P Q d s) left
  have cj : Support u R F c j P Q := ⟨s.1,cp,s.2.2.1,cq,s.2.2.2.2⟩
  have hi := h.block c j i P Q ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ cj
  rcases le_total (price (u i) ∅ Q) (price (u i) ∅ P) with l | r
  · exact shortDrop (h.pos j) s.1 (shortFav (h.pos i) (zero i) hi l).2.2
      ⟨s.2.2.1.le,s.2.2.2.2⟩
  rw [score_swap] at hi
  obtain ⟨iq,ip,_⟩ := shortFav (h.pos i) (zero i) hi r
  have ci : Support u R F c i P Q := ⟨s.1,cp,iq,cq,ip⟩
  have hj := h.block c i j P Q ⟨d.2.1.symm,d.2.2.symm,d.1⟩ ci
  apply shortRev
  rcases le_total (price (u j) ∅ Q) (price (u j) ∅ P) with l | r
  · exact shortDrop (h.pos i) s.1 (shortFav (h.pos j) (zero j) hj l).2.2 ⟨iq.le,ip⟩
  rw [score_swap] at hj
  exact shortDrop (h.pos i) s.1.rev (shortFav (h.pos j) (zero j) hj r).2.2
    ⟨s.2.1.le,s.2.2.2.1⟩

lemma shorten (h : ActiveData u F R T a b c) :
    ∃ (X Y : Bag m) (g : Fin m), Disjoint X Y ∧ X ∪ Y ⊆ R ∧
      R \ (X ∪ Y) = {g} ∧ Take u F a X Y ∧ Take u F b Y X := by
  obtain ⟨P,Q,s⟩ := h.start
  rcases le_total (price (u c) ∅ Q) (price (u c) ∅ P) with l | r
  · exact shortenLeft h h.apart s l
  exact shortRev (shortenLeft h ⟨h.apart.1.symm,h.apart.2.2,h.apart.2.1⟩ s.rev r)

end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y : Bag m}
  {a b c : I} {g p : Fin m}

/-- With two spares, c either accepts T or can take a preferred seat. -/
lemma shapeTwo (h : ActiveData u F R T a b c) (nw : ¬ Witness u F (R ∪ T))
    (nr : ¬ RestAt u F R T a b c) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (gp : g ≠ p) (gg : g ∈ R \ (X ∪ Y)) (pp : p ∈ R \ (X ∪ Y))
    (ax : Take u F a X Y) (byy : Take u F b Y X) : False := by
  have atx := h.first.le.trans ax.1
  have bty := h.second.le.trans byy.1
  have high : ¬ (EfxTwin.V (u c) X ≤ F c ∧ EfxTwin.V (u c) Y ≤ F c) := by
    rintro ⟨x,y⟩
    exact nr ⟨X,Y,xy,s,ax,byy,pass_le (h.pos c) (x.trans h.third.ge),
      pass_le (h.pos c) (y.trans h.third.ge)⟩
  rcases le_total (EfxTwin.V (u c) Y) (EfxTwin.V (u c) X) with ord|ord
  · have big : F c < EfxTwin.V (u c) X :=
      lt_of_not_ge fun lo => high ⟨lo,ord.trans lo⟩
    exact EfxTwoSpare.twoSpare h.pos h.dt nw h.omission h.apart xy s gp gg pp ax byy
      atx bty ⟨big.le,pass_le (h.pos c) ord⟩
  · have big : F c < EfxTwin.V (u c) Y :=
      lt_of_not_ge fun lo => high ⟨ord.trans lo,lo⟩
    rw [union_comm X Y] at s gg pp
    exact EfxTwoSpare.twoSpare h.pos h.dt nw h.omission
      ⟨h.apart.1.symm,h.apart.2.2,h.apart.2.1⟩ xy.symm s gp gg pp byy ax
      bty atx ⟨big.le,pass_le (h.pos c) ord⟩

/-- A deletion paying a the floor and the whole second seat frees a second good. -/
lemma shapeCut (h : ActiveData u F R T a b c) (nw : ¬ Witness u F (R ∪ T))
    (nr : ¬ RestAt u F R T a b c) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (gg : g ∈ R \ (X ∪ Y)) (byy : Take u F b Y X) (px : p ∈ X)
    (pay : F a ≤ EfxTwin.V (u a) (X.erase p))
    (beat : EfxTwin.V (u a) Y ≤ EfxTwin.V (u a) (X.erase p)) : False := by
  have sub : X.erase p ∪ Y ⊆ X ∪ Y := union_subset_union (erase_subset _ _) Subset.rfl
  have gp : g ≠ p := fun eq =>
    (mem_sdiff.mp gg).2 (mem_union_left _ (eq.symm ▸ px))
  have g' : g ∈ R \ (X.erase p ∪ Y) :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp gg).1,fun t => (mem_sdiff.mp gg).2 (sub t)⟩
  have p' : p ∈ R \ (X.erase p ∪ Y) :=
    mem_sdiff.mpr ⟨s (mem_union_left _ px),fun t =>
      (mem_union.mp t).elim (notMem_erase _ _) (disjoint_left.mp xy px)⟩
  exact shapeTwo h nw nr (xy.mono_left (erase_subset p X)) (sub.trans s) gp g' p'
    ⟨pay,pass_le (h.pos a) beat⟩
    ⟨byy.1,pass_shrink (h.pos b) byy.2 Subset.rfl (erase_subset p X)⟩

lemma shape (h : ActiveData u F R T a b c) (nw : ¬ Witness u F (R ∪ T))
    (nr : ¬ RestAt u F R T a b c) (xy : Disjoint X Y) (s : X ∪ Y ⊆ R)
    (e : R \ (X ∪ Y) = {g}) (ax : Take u F a X Y) (byy : Take u F b Y X)
    (win : price (u c) ∅ Y ≤ price (u c) ∅ X) :
    EfxTwin.V (u a) Y < F a ∧ price (u a) ∅ X < F a ∧
      max (F c) (EfxTwin.V (u c) Y) < price (u c) ∅ X ∧ Take u F c X Y := by
  have gg : g ∈ R \ (X ∪ Y) := by simp [e]
  have high : F c < price (u c) ∅ X := by
    by_contra! lo
    exact nr ⟨X,Y,xy,s,ax,byy,
      fun _ t => (erasePrice t).trans (lo.trans h.third.ge),
      fun _ t => (erasePrice t).trans (win.trans (lo.trans h.third.ge))⟩
  have top : price (u c) ∅ X ≤ EfxTwin.V (u c) X :=
    priceLe ((sm (h.pos c)).monotone (empty_subset X)) (pass_le (h.pos c) le_rfl)
  have cx : Take u F c X Y :=
    ⟨high.le.trans top,fun _ t => (erasePrice t).trans (win.trans top)⟩
  have unique (second : Take u F a Y X ∨ Take u F c Y X) : False :=
    EfxOneSpare.oneSpare h.pos h.dt nw h.omission h.apart xy s gg ax byy
      (.inl cx) (.inr cx) second
  have cy : EfxTwin.V (u c) Y < price (u c) ∅ X := by
    by_contra! lo
    exact unique (.inr ⟨high.le.trans lo,fun _ t => (erasePrice t).trans lo⟩)
  have ay : EfxTwin.V (u a) Y < F a := by
    by_contra! pay
    apply unique
    refine .inl ⟨pay,?_⟩
    intro p px
    by_contra! beat
    exact shapeCut h nw nr xy s gg byy px (pay.trans beat.le) beat.le
  refine ⟨ay,?_,max_lt_iff.mpr ⟨high,cy⟩,cx⟩
  have mem := max'_mem (insert (EfxTwin.V (u a) ∅)
    (X.image (fun p => EfxTwin.V (u a) (X.erase p)))) (insert_nonempty _ _)
  change price (u a) ∅ X ∈ _ at mem
  rcases mem_insert.mp mem with eq|img
  · rw [eq]
    exact ((sm (h.pos a)).monotone (empty_subset T)).trans_lt h.first
  obtain ⟨p,px,eq⟩ := mem_image.mp img
  rw [← eq]
  exact lt_of_not_ge fun pay => shapeCut h nw nr xy s gg byy px pay (ay.le.trans pay)

end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y : Bag m} {a b c : I} {g : Fin m}

lemma ActiveData.rev (h : ActiveData u F R T a b c) : ActiveData u F R T b a c := by
  obtain ⟨P,Q,s⟩ := h.start
  exact ⟨⟨h.apart.1.symm,h.apart.2.2,h.apart.2.1⟩,h.pos,h.inj,h.nt,h.dt,h.second,h.first,
    h.third,h.miss,⟨Q,P,s.rev⟩,h.block,h.omission⟩

lemma RestAt.rev (r : RestAt u F R T b a c) : RestAt u F R T a b c := by
  obtain ⟨X,Y,xy,s,bx,ay,cx,cy⟩ := r
  exact ⟨Y,X,xy.symm,by rwa [union_comm],ay,bx,cy,cx⟩

/-- The unshared holder must see the shared seat below her floor.
Otherwise the two deletion bounds fix the occupied seat for c, leaving a
possible division of R for which the third row would have no objection. -/
lemma underpaid (h : ActiveData u F R T a b c)
    (nw : ¬ Witness u F (R ∪ T)) (nc : ¬ Complete u F (R ∪ T))
    (xy : Disjoint X Y) (s : X ∪ Y ⊆ R) (gg : g ∈ R \ (X ∪ Y))
    (ax : Take u F a X Y) (byy : Take u F b Y X)
    (cx : Take u F c X Y) (small : price (u a) ∅ X < F a)
    (e : R \ (X ∪ Y) = {g}) (ay : EfxTwin.V (u a) Y < F a)
    (cy : EfxTwin.V (u c) Y < price (u c) ∅ X) :
    EfxTwin.V (u b) X < F b ∧
      (Trade u F R T X Y a c b g ∨ Trade u F R T X Y c a b g) := by
  have d : Apart a c b := ⟨h.apart.2.1,h.apart.1,h.apart.2.2.symm⟩
  have d' : Apart c a b := ⟨d.1.symm,d.2.2,d.2.1⟩
  have la : EfxTwin.V (u a) Y < rate u F a X := ay.trans_le (le_max_left _ _)
  have lc : EfxTwin.V (u c) Y < rate u F c X := cy.trans_le (le_max_right _ _)
  by_cases hit : ∃ p ∈ R \ X, rate u F a X ≤ EfxTwin.V (u a) ((R \ X).erase p)
  · obtain ⟨p,hp,up⟩ := hit
    exact fixedSeat h.pos h.dt nw nc h.omission d xy s gg ax cx byy e la lc p hp up
  by_cases hit' : ∃ p ∈ R \ X, rate u F c X ≤ EfxTwin.V (u c) ((R \ X).erase p)
  · obtain ⟨p,hp,up⟩ := hit'
    obtain ⟨low,tr⟩ := fixedSeat h.pos h.dt nw nc h.omission d' xy s gg cx ax byy e lc la p hp up
    exact ⟨low,tr.symm⟩
  push Not at hit hit'
  exfalso
  have xr : X ⊆ R := subset_union_left.trans s
  have yr : Y ⊆ R \ X := subset_sdiff.mpr ⟨subset_union_right.trans s,xy.symm⟩
  have cp : rate u F c X ≤ EfxTwin.V (u c) X := (canPay h.pos).mp
    ⟨cx.1,pass_le (h.pos c) le_rfl⟩
  have st : Support u R F c b X (R \ X) :=
    ⟨⟨disjoint_sdiff_self_right,union_sdiff_of_subset xr⟩,
      cx.1.lt_of_ne (h.miss c X xr).symm,
      (byy.1.lt_of_ne (h.miss b Y (subset_union_right.trans s)).symm).trans_le
        ((sm (h.pos b)).monotone yr),
      fun _ ht => (hit' _ ht).le.trans cp,pass_shrink (h.pos b) byy.2 yr Subset.rfl⟩
  have up := h.block _ _ a _ _ ⟨d.2.2,d.1.symm,d.2.1.symm⟩ st
  have rt : rate u F a X = F a := max_eq_left small.le
  have zero := ((sm (h.pos a)).monotone (empty_subset T)).trans h.first.le
  exact up.not_ge (max_le small.le (priceLe zero (fun _ ht => (hit _ ht).le.trans rt.le)))

def PairAt (u : Rows m) (F : I → ℝ) (R X Y : Bag m) (a b : I) (g : Fin m) :=
  Disjoint X Y ∧ X ∪ Y ⊆ R ∧ R \ (X ∪ Y) = {g} ∧ Take u F a X Y ∧ Take u F b Y X

def MinimalPair (u : Rows m) (F : I → ℝ) (a b : I) (X Y : Bag m) :=
  EfxTwin.V (u a) Y < F a ∧ price (u a) ∅ X < F a ∧
  EfxTwin.V (u b) X < F b ∧ price (u b) ∅ Y < F b

def HighSide (u : Rows m) (F : I → ℝ) (R T : Bag m) (a b c : I)
    (X Y : Bag m) (g : Fin m) :=
  max (F c) (EfxTwin.V (u c) Y) < price (u c) ∅ X ∧
  ¬ Pass (u b) Y (insert g T) ∧
  EfxTwin.V (u a) ((R ∪ T) \ X) < 2 * F a ∧
  EfxTwin.V (u c) ((R ∪ T) \ X) < 2 * price (u c) ∅ X ∧
  2 * EfxTwin.V (u b) Y < EfxTwin.V (u b) ((R ∪ T) \ X) ∧
  (Trade u F R T X Y a c b g ∨ Trade u F R T X Y c a b g)

lemma costSide (h : ActiveData u F R T a b c)
    (nw : ¬ Witness u F (R ∪ T)) (nc : ¬ Complete u F (R ∪ T))
    (nr : ¬ RestAt u F R T a b c) (pair : PairAt u F R X Y a b g)
    (win : price (u c) ∅ Y ≤ price (u c) ∅ X) :
    MinimalPair u F a b X Y ∧ HighSide u F R T a b c X Y g := by
  obtain ⟨xy,s,e,ax,byy⟩ := pair
  have gg : g ∈ R \ (X ∪ Y) := by simp [e]
  obtain ⟨ay,lo,up,cx⟩ := shape h nw nr xy s e ax byy win
  obtain ⟨bx,tr⟩ := underpaid h nw nc xy s gg ax byy cx lo e ay (max_lt_iff.mp up).2
  have ly : price (u b) ∅ Y < F b := by
    have mem := max'_mem (insert (EfxTwin.V (u b) ∅)
      (Y.image (fun p => EfxTwin.V (u b) (Y.erase p)))) (insert_nonempty _ _)
    change price (u b) ∅ Y ∈ _ at mem
    rcases mem_insert.mp mem with eq|img
    · exact eq.trans_lt (((sm (h.pos b)).monotone (empty_subset T)).trans_lt h.second)
    obtain ⟨p,py,eq⟩ := mem_image.mp img
    rw [← eq]
    have sn : Y ∪ X ⊆ R := by rwa [union_comm]
    have gn : g ∈ R \ (Y ∪ X) := by rwa [union_comm]
    exact lt_of_not_ge fun pay =>
      shapeCut h.rev nw (fun z => nr z.rev) xy.symm sn gn ax py pay (bx.le.trans pay)
  have d : Apart a c b := ⟨h.apart.2.1,h.apart.1,h.apart.2.2.symm⟩
  have ua := (sharedBound h.pos h.dt nw nc h.omission d xy s gg ax cx byy).1
  have uc := (sharedBound h.pos h.dt nw nc h.omission
    (show Apart c a b from ⟨d.1.symm,d.2.2,d.2.1⟩) xy s gg cx ax byy).1
  rw [rate,max_eq_left lo.le] at ua
  rw [rate,max_eq_right (max_lt_iff.mp up).1.le] at uc
  have reject := lone h.pos h.dt nw h.omission d xy s gg ax cx byy
  refine ⟨⟨ay,lo,bx,ly⟩,up,reject,ua,uc,?_,tr⟩
  have sub : Y ∪ insert g T ⊆ (R ∪ T) \ X := by
    have dt := h.dt
    simp only [disjoint_left,mem_sdiff,mem_union,mem_insert,subset_iff] at dt gg s xy ⊢
    grind
  have yt : Disjoint Y (insert g T) := disjoint_insert_right.mpr
    ⟨fun f => (mem_sdiff.mp gg).2 (mem_union_right X f),h.dt.mono_left (subset_union_right.trans s)⟩
  have lt := lt_of_not_ge (fun e => reject (pass_le (h.pos b) e))
  have add := (show Split (Y ∪ insert g T) Y (insert g T) from ⟨yt,rfl⟩).sum (u b)
  apply lt_of_lt_of_le _ ((sm (h.pos b)).monotone sub)
  linarith only [add,lt]

end EfxSpare

open Finset EfxSpare EfxTwin EfxThreeFree

theorem efx_one_active_minimal_pair {m : ℕ} {u : Rows m} {F : I → ℝ} {R T : Bag m} {a b c : I}
    (h : ActiveData u F R T a b c) :
    (∃ X Y g, PairAt u F R X Y a b g) ∧
    (Witness u F (R ∪ T) ∨ Complete u F (R ∪ T) ∨ RestAt u F R T a b c ∨
      (∀ X Y g, PairAt u F R X Y a b g →
        MinimalPair u F a b X Y ∧
        (HighSide u F R T a b c X Y g ∨ HighSide u F R T b a c Y X g))) := by
  refine ⟨shorten h,?_⟩
  by_cases nw : Witness u F (R ∪ T)
  · exact .inl nw
  by_cases nc : Complete u F (R ∪ T)
  · exact .inr (.inl nc)
  by_cases nr : RestAt u F R T a b c
  · exact .inr (.inr (.inl nr))
  refine .inr (.inr (.inr ?_))
  intro X Y g p
  rcases le_total (price (u c) ∅ Y) (price (u c) ∅ X) with l|l
  · obtain ⟨q,r⟩ := costSide h nw nc nr p l
    exact ⟨q,.inl r⟩
  have q : PairAt u F R Y X b a g :=
    ⟨p.1.symm,by rw [union_comm]; exact p.2.1,by rw [union_comm]; exact p.2.2.1,
      p.2.2.2.2,p.2.2.2.1⟩
  obtain ⟨⟨i,j,k,t⟩,r⟩ := costSide h.rev nw nc (fun v => nr v.rev) q l
  exact ⟨⟨k,t,i,j⟩,.inr r⟩
