import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_spare_pair_reduction

Topic: fair_division   Node: f03f25fa8eef

Provenance: helper lemma. OP-7, IN-3918. Adapt the local argument of arXiv:2612.45371, Lemmas C.5, C.6, C.9 and Proposition D.3. The two prices here are independent. This statement stops before using the completion theorem.

Three positive additive helpers have lower bounds F and higher bounds L. The goods comprise disjoint sets R and T, with T worth at most L to each. Whenever two helpers receive disjoint parts of R, reach F and pass mutual EFX, each unused good of R added to T makes at least one holder fail a deletion test. Suppose a and b can divide R in mutual EFX strictly above L, and in every such division helper c values an occupied deletion strictly above her L. Then one of two alternatives holds. There is a partial EFX allocation on R and T meeting F in which one helper weakly prefers her own bundle to a second bundle that itself meets her floor and covers all deletions of the third. Or c and one other helper can share R leaving one or two goods unused, with both above L, c covering all deletions of the other seat, the other helper not envying c, and the missing helper valuing every deletion of either seat at most at her L.
-/

set_option maxHeartbeats 900000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ}
def Take (u : Rows m) (F : I → ℝ) (a : I) (X Y : Bag m) :=
  F a ≤ EfxTwin.V (u a) X ∧ Pass (u a) X Y
def Witness (u : Rows m) (F : I → ℝ) (S : Bag m) :=
  ∃ (a b c : I) (X Y Z : Bag m), Apart a b c ∧
    Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z ⊆ S ∧
    EfxTwin.V (u a) Y ≤ EfxTwin.V (u a) X ∧ Take u F a Y Z ∧
    Take u F b Y Z ∧ Pass (u b) Y X ∧ Take u F c Z Y ∧ Pass (u c) Z X
def Omit (u : Rows m) (F : I → ℝ) (R T : Bag m) :=
  ∀ (a b : I) (X Y : Bag m) (g : Fin m), a ≠ b → Disjoint X Y → X ∪ Y ⊆ R →
    g ∈ R \ (X ∪ Y) → Take u F a X Y → Take u F b Y X →
    Pass (u a) X (insert g T) → Pass (u b) Y (insert g T) → False
end EfxSpare
namespace EfxOneSpare
open Finset EfxTwin EfxThreeFree EfxSpare
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y : Bag m} {a b c : I} {g : Fin m}

/-- When both seats have two takers and everyone can sit, either seat can
be left to another taker after removing any one helper. -/
lemma remainingPair (d : Apart a b c)
    (ax : Take u F a X Y) (byy : Take u F b Y X)
    (cxy : Take u F c X Y ∨ Take u F c Y X)
    (secondX : Take u F b X Y ∨ Take u F c X Y)
    (secondY : Take u F a Y X ∨ Take u F c Y X) (i : I) :
    ∃ j k, Apart i j k ∧ Take u F j X Y ∧ Take u F k Y X := by
  obtain ⟨ab, ac, bc⟩ := d
  rcases EfxThird.all3 ab ac bc i with rfl | rfl | rfl
  · by_cases cx : Take u F c X Y
    · exact ⟨c, b, ⟨ac, ab, bc.symm⟩, cx, byy⟩
    exact ⟨b, c, ⟨ab, ac, bc⟩, secondX.resolve_right cx, cxy.resolve_left cx⟩
  · by_cases cy : Take u F c Y X
    · exact ⟨a, c, ⟨ab.symm, bc, ac⟩, ax, cy⟩
    exact ⟨c, a, ⟨bc, ab.symm, ac.symm⟩, cxy.resolve_right cy, secondY.resolve_right cy⟩
  exact ⟨a, b, ⟨ac.symm, bc.symm, ab⟩, ax, byy⟩

lemma oneSpare (_hu : ∀ i, Pos (u i)) (dt : Disjoint R T) (nw : ¬ Witness u F (R ∪ T))
    (om : Omit u F R T) (d : Apart a b c) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gg : g ∈ R \ (X ∪ Y)) (ax : Take u F a X Y) (byy : Take u F b Y X)
    (cxy : Take u F c X Y ∨ Take u F c Y X)
    (secondX : Take u F b X Y ∨ Take u F c X Y)
    (secondY : Take u F a Y X ∨ Take u F c Y X) : False := by
  classical
  -- Minimize over all acceptable choices of seat, including the alternatives.
  let wants (Z : Bag m) := ∃ i : I,
    (Take u F i X Y ∧ EfxTwin.V (u i) X < EfxTwin.V (u i) Z) ∨
    (Take u F i Y X ∧ EfxTwin.V (u i) Y < EfxTwin.V (u i) Z)
  let options := (insert g T).powerset.filter wants
  have ne : options.Nonempty := by
    by_contra none
    apply om a b X Y g d.1 xy sub gg ax byy
    · intro h hh
      by_contra! lt
      exact none ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (erase_subset h (insert g T)),
        a, Or.inl ⟨ax, lt⟩⟩⟩
    intro h hh
    by_contra! lt
    exact none ⟨_, mem_filter.mpr ⟨mem_powerset.mpr (erase_subset h (insert g T)),
      b, Or.inr ⟨byy, lt⟩⟩⟩
  obtain ⟨Z, hz, low⟩ := options.exists_min_image card ne
  obtain ⟨zz, i, win⟩ := mem_filter.mp hz
  have sz : Z ⊆ insert g T := mem_powerset.mp zz
  have safe (h) (hh : h ∈ Z) : ¬ wants (Z.erase h) := by
    intro w
    exact (card_erase_lt_of_mem hh).not_ge (low _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset h Z).trans sz), w⟩))
  obtain ⟨j, k, ijk, jx, ky⟩ := remainingPair d ax byy cxy secondX secondY i
  have jp : Pass (u j) X Z := fun h hh =>
    le_of_not_gt fun lt => safe h hh ⟨j, Or.inl ⟨jx, lt⟩⟩
  have kp : Pass (u k) Y Z := fun h hh =>
    le_of_not_gt fun lt => safe h hh ⟨k, Or.inr ⟨ky, lt⟩⟩
  have sep : Disjoint Z (X ∪ Y) := by
    refine disjoint_left.mpr fun h hh hin => ?_
    rcases mem_insert.mp (sz hh) with rfl | ht
    · exact (mem_sdiff.mp gg).2 hin
    exact disjoint_left.mp dt (sub hin) ht
  obtain ⟨zx, zy⟩ := disjoint_union_right.mp sep
  have zsub : Z ⊆ R ∪ T := sz.trans
    (insert_subset (mem_union_left T (mem_sdiff.mp gg).1) subset_union_right)
  have all : Z ∪ X ∪ Y ⊆ R ∪ T := by
    rw [union_assoc]
    exact union_subset zsub (sub.trans subset_union_left)
  apply nw
  rcases win with ⟨ix, lt⟩ | ⟨iy, lt⟩
  · exact ⟨i, j, k, Z, X, Y, ijk, zx, zy, xy, all, lt.le, ix, jx, jp, ky, kp⟩
  have rev : Z ∪ Y ∪ X ⊆ R ∪ T := by
    rwa [union_assoc, union_comm Y X, ← union_assoc]
  exact ⟨i, k, j, Z, Y, X, ⟨ijk.2.1, ijk.1, ijk.2.2.symm⟩, zy, zx, xy.symm,
    rev, lt.le, iy, ky, kp, jx, jp⟩

end EfxOneSpare
namespace EfxTwoSpare
open Finset EfxTwin EfxThreeFree EfxSpare

variable {m : ℕ} {u : Rows m} {F : I → ℝ} {i j k a b c : I}
  {R T M X Y W Z P Q : Bag m} {g h : Fin m}

def Light (u : Rows m) (i j : I) (X W : Bag m) : Prop :=
  Pass (u i) X W ∧ Pass (u j) X W

/-- The inclusion-minimal choice in the proof of C.5. -/
lemma firstChoice (hu : ∀ r, Pos (u r))
    (z : EfxTwin.V (u i) X ≤ EfxTwin.V (u i) Z ∨
         EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Z) :
    ∃ H ⊆ Z, (EfxTwin.V (u i) X ≤ EfxTwin.V (u i) H ∨
        EfxTwin.V (u j) X ≤ EfxTwin.V (u j) H) ∧ Light u i j X H ∧
        ∀ g ∈ H, Light u i j X (H.erase g) := by
  classical
  let wins (U : Bag m) := EfxTwin.V (u i) X ≤ EfxTwin.V (u i) U ∨
    EfxTwin.V (u j) X ≤ EfxTwin.V (u j) U
  obtain ⟨H,hm,lo⟩ := (Z.powerset.filter wins).exists_min_image card
    ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,z⟩⟩
  obtain ⟨hz,win⟩ := mem_filter.mp hm
  have sub := mem_powerset.mp hz
  have small (t) (ht : t ∈ H) : ¬ wins (H.erase t) := by
    intro w
    exact (card_erase_lt_of_mem ht).not_ge (lo _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),w⟩))
  have light : Light u i j X H :=
    ⟨fun t ht => (lt_of_not_ge (fun e => small t ht (Or.inl e))).le,
     fun t ht => (lt_of_not_ge (fun e => small t ht (Or.inr e))).le⟩
  exact ⟨H,sub,win,light,fun t _ =>
    ⟨pass_shrink (hu i) light.1 Subset.rfl (erase_subset t H),
     pass_shrink (hu j) light.2 Subset.rfl (erase_subset t H)⟩⟩

/-- C.5 with the maximality test already supplied. Every deletion
of the minimal choice is light, so k would cover it on deletion. -/
lemma compareLight (hu : ∀ r, Pos (u r)) (nw : ¬ Witness u F M)
    (d : Apart i j k) (xw : Disjoint X W) (xz : Disjoint X Z) (wz : Disjoint W Z)
    (xm : X ⊆ M) (wm : W ⊆ M) (zm : Z ⊆ M)
    (ix : Take u F i X W) (jx : Take u F j X W) (kw : Take u F k W X)
    (top : ∀ D ⊆ Z, Light u i j X D → EfxTwin.V (u k) D ≤ EfxTwin.V (u k) W) :
    Light u i j X Z ∧ EfxTwin.V (u k) Z ≤ EfxTwin.V (u k) W := by
  have no : ¬ (EfxTwin.V (u i) X ≤ EfxTwin.V (u i) Z ∨
      EfxTwin.V (u j) X ≤ EfxTwin.V (u j) Z) := by
    intro z
    obtain ⟨H,hz,win,l,cut⟩ := firstChoice hu z
    have kh : Pass (u k) W H := fun t ht =>
      top _ ((erase_subset _ _).trans hz) (cut _ ht)
    have all : H ∪ X ∪ W ⊆ M := union_subset (union_subset (hz.trans zm) xm) wm
    apply nw
    rcases win with e|e
    · exact ⟨i,j,k,H,X,W,d,xz.symm.mono_left hz,wz.symm.mono_left hz,xw,all,
        e,ix,jx,l.2,kw,kh⟩
    · exact ⟨j,i,k,H,X,W,⟨d.1.symm,d.2.2,d.2.1⟩,xz.symm.mono_left hz,
        wz.symm.mono_left hz,xw,all,e,jx,ix,l.1,kw,kh⟩
  have l : Light u i j X Z :=
    ⟨pass_le (hu i) (lt_of_not_ge (fun e => no (.inl e))).le,
     pass_le (hu j) (lt_of_not_ge (fun e => no (.inr e))).le⟩
  exact ⟨l,top Z Subset.rfl l⟩

/-- C.6. If a maximizing subset lies in Q, comparison makes all of
P light, so P can be chosen even when the values tie. -/
lemma selectLight (hu : ∀ r, Pos (u r)) (nw : ¬ Witness u F M)
    (d : Apart i j k) (xp : Disjoint X P) (xq : Disjoint X Q) (pq : Disjoint P Q)
    (xm : X ⊆ M) (pm : P ⊆ M) (qm : Q ⊆ M)
    (yp : Y ⊆ P) (ix : Take u F i X Y) (jx : Take u F j X Y) (ky : Take u F k Y X)
    (ord : EfxTwin.V (u k) Q ≤ EfxTwin.V (u k) P) :
    ∃ W ⊆ P, Take u F i X W ∧ Take u F k W X ∧ Pass (u i) X Q ∧ Pass (u k) W Q := by
  classical
  let test (D : Bag m) := (D ⊆ P ∨ D ⊆ Q) ∧ Light u i j X D
  obtain ⟨W,hw,best⟩ := (univ.filter test).exists_max_image (EfxTwin.V (u k))
    ⟨Y,mem_filter.mpr ⟨mem_univ _,Or.inl yp,ix.2,jx.2⟩⟩
  have top (D : Bag m) (s : D ⊆ P ∨ D ⊆ Q) (l : Light u i j X D) :
      EfxTwin.V (u k) D ≤ EfxTwin.V (u k) W :=
    best _ (mem_filter.mpr ⟨mem_univ _,s,l⟩)
  have more (D : Bag m) (le : EfxTwin.V (u k) Y ≤ EfxTwin.V (u k) D) :
      Take u F k D X := ⟨ky.1.trans le,fun t ht => (ky.2 t ht).trans le⟩
  have kw := more W (top Y (.inl yp) ⟨ix.2,jx.2⟩)
  obtain ⟨side,l⟩ := (mem_filter.mp hw).2
  have iw : Take u F i X W := ⟨ix.1,l.1⟩
  have jw : Take u F j X W := ⟨jx.1,l.2⟩
  rcases side with wp|wq
  · obtain ⟨lq,le⟩ := compareLight hu nw d (xp.mono_right wp) xq (pq.mono_left wp)
      xm (wp.trans pm) qm iw jw kw (fun D s => top D (.inr s))
    exact ⟨W,wp,iw,kw,lq.1,pass_le (hu k) le⟩
  · have lp := (compareLight hu nw d (xq.mono_right wq) xp (pq.symm.mono_left wq)
      xm (wq.trans qm) pm iw jw kw (fun D s => top D (.inl s))).1
    have ip : Take u F i X P := ⟨ix.1,lp.1⟩
    have jp : Take u F j X P := ⟨jx.1,lp.2⟩
    have kp := more P ((sm (hu k)).monotone yp)
    have lq := (compareLight hu nw d xp xq pq xm pm qm ip jp kp
      (fun _ s _ => ((sm (hu k)).monotone s).trans ord)).1
    exact ⟨P,Subset.rfl,ip,kp,lq.1,pass_le (hu k) ord⟩

lemma orderedSpare (hu : ∀ i, Pos (u i)) (dt : Disjoint R T)
    (nw : ¬ Witness u F (R ∪ T)) (om : Omit u F R T) (d : Apart a b c)
    (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gh : g ≠ h) (gg : g ∈ R \ (X ∪ Y)) (hh : h ∈ R \ (X ∪ Y))
    (ax : Take u F a X Y) (byy : Take u F b Y X)
    (bty : EfxTwin.V (u b) T ≤ EfxTwin.V (u b) Y)
    (cx : Take u F c X Y) (le : u b g ≤ u b h) : False := by
  obtain ⟨gr,go⟩ := mem_sdiff.mp gg
  obtain ⟨hr,ho⟩ := mem_sdiff.mp hh
  have gx : g ∉ X := fun e => go (mem_union_left _ e)
  have gy : g ∉ Y := fun e => go (mem_union_right _ e)
  have hx : h ∉ X := fun e => ho (mem_union_left _ e)
  have hy : h ∉ Y := fun e => ho (mem_union_right _ e)
  have gt : g ∉ T := disjoint_left.mp dt gr
  have xr : X ⊆ R := (show X ⊆ X ∪ Y from subset_union_left).trans sub
  have yr : Y ⊆ R := (show Y ⊆ X ∪ Y from subset_union_right).trans sub
  have pr : insert h Y ⊆ R := insert_subset hr yr
  have gp : g ∉ insert h Y := by simp [gh,gy]
  have xp : Disjoint X (insert h Y) := disjoint_insert_right.mpr ⟨hx,xy⟩
  have xq : Disjoint X (insert g T) :=
    disjoint_insert_right.mpr ⟨gx,dt.mono_left xr⟩
  have pq : Disjoint (insert h Y) (insert g T) :=
    disjoint_insert_right.mpr ⟨gp,dt.mono_left pr⟩
  have ord : EfxTwin.V (u b) (insert g T) ≤ EfxTwin.V (u b) (insert h Y) := by
    unfold EfxTwin.V additive_valuation at bty ⊢
    rw [sum_insert gt,sum_insert hy]
    exact add_le_add le bty
  have qm : insert g T ⊆ R ∪ T := insert_subset (mem_union_left _ gr) subset_union_right
  obtain ⟨W,wp,aw,bw,aq,bq⟩ := selectLight hu nw
    (show Apart a c b from ⟨d.2.1,d.1,d.2.2.symm⟩) xp xq pq
    (xr.trans subset_union_left) (pr.trans subset_union_left) qm
    (subset_insert _ _) ax cx byy ord
  refine om a b X W g d.1 (xp.mono_right wp) (union_subset xr (wp.trans pr)) ?_ aw bw aq bq
  exact mem_sdiff.mpr ⟨gr,fun e => (mem_union.mp e).elim gx (fun t => gp (wp t))⟩

/-- C.9(ii), in the orientation where c can take the first seat. -/
lemma twoSpare (hu : ∀ i, Pos (u i)) (dt : Disjoint R T)
    (nw : ¬ Witness u F (R ∪ T)) (om : Omit u F R T) (d : Apart a b c)
    (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gh : g ≠ h) (gg : g ∈ R \ (X ∪ Y)) (hh : h ∈ R \ (X ∪ Y))
    (ax : Take u F a X Y) (byy : Take u F b Y X)
    (_atx : EfxTwin.V (u a) T ≤ EfxTwin.V (u a) X)
    (bty : EfxTwin.V (u b) T ≤ EfxTwin.V (u b) Y)
    (cx : Take u F c X Y) : False := by
  rcases le_total (u b g) (u b h) with l|l
  · exact orderedSpare hu dt nw om d xy sub gh gg hh ax byy bty cx l
  · exact orderedSpare hu dt nw om d xy sub gh.symm hh gg ax byy bty cx l

end EfxTwoSpare

/- Three unused goods, following arXiv:2612.45371, Lemma C.9(iii)(a).
   The two old receipts themselves can serve as the floors. -/
set_option maxHeartbeats 900000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {R X Y S P Q : Bag m} {f b : Row m} {x y z : Fin m}

private def Gain (f b : Row m) (R X Y : Bag m) :=
  ∃ g ∈ R, ∃ U W : Bag m, Disjoint U W ∧ U ∪ W ⊆ R.erase g ∧
    Pass f U W ∧ Pass b W U ∧
    EfxTwin.V f X + f g ≤ EfxTwin.V f U ∧ EfxTwin.V b Y + b g ≤ EfxTwin.V b W

private lemma addItem (f : Row m) (hx : x ∉ X) :
    EfxTwin.V f (insert x X) = EfxTwin.V f X + f x := by
  unfold EfxTwin.V additive_valuation
  rw [sum_insert hx, add_comm]

private lemma placeSets (dis : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xr : x ∈ R \ (X ∪ Y)) (yr : y ∈ R \ (X ∪ Y)) (zr : z ∈ R \ (X ∪ Y)) :
    Disjoint (insert x X) (insert y Y) ∧
      insert x X ∪ insert y Y ⊆ R.erase z := by
  have inc : ∀ t ∈ X ∪ Y, t ∈ R := fun _ ht => sub ht
  simp only [disjoint_left,mem_sdiff,mem_union,mem_insert] at dis xr yr zr inc ⊢
  constructor
  · grind
  · intro t ht
    simp only [mem_union,mem_insert,mem_erase] at ht ⊢
    grind

private lemma place (pf : Pos f) (pb : Pos b) (dis : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xr : x ∈ R \ (X ∪ Y)) (yr : y ∈ R \ (X ∪ Y)) (zr : z ∈ R \ (X ∪ Y))
    (fx : f z ≤ f x) (by' : b z ≤ b y)
    (fa : EfxTwin.V f Y + f y ≤ EfxTwin.V f X + f x)
    (bb : EfxTwin.V b X + b x ≤ EfxTwin.V b Y + b y) : Gain f b R X Y := by
  obtain ⟨d,s⟩ := placeSets dis sub xy xz yz xr yr zr
  have nx : x ∉ X := fun h => (mem_sdiff.mp xr).2 (mem_union_left _ h)
  have ny : y ∉ Y := fun h => (mem_sdiff.mp yr).2 (mem_union_right _ h)
  refine ⟨z,(mem_sdiff.mp zr).1,_,_,d,s,pass_le pf ?_,pass_le pb ?_,?_,?_⟩
  · rwa [addItem f nx,addItem f ny]
  · rwa [addItem b nx,addItem b ny]
  · rw [addItem f nx]
    exact add_le_add le_rfl fx
  · rw [addItem b ny]
    exact add_le_add le_rfl by'

private lemma balancedAt (pf : Pos f) (d : Split S X Y)
    (h : EfxTwin.V f X ≤ EfxTwin.V f Y) :
    ∃ U W, Split S U W ∧ EfxTwin.V f X ≤ EfxTwin.V f U ∧ EfxTwin.V f X ≤ EfxTwin.V f W ∧
      Pass f U W ∧ Pass f W U := by
  classical
  let F := univ.filter fun z : Bag m × Bag m => Split S z.1 z.2
  obtain ⟨⟨U,W⟩,e,k⟩ := F.exists_max_image (fun z => min (EfxTwin.V f z.1) (EfxTwin.V f z.2))
    ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,d⟩⟩
  have dd : Split S U W := (mem_filter.mp e).2
  have top (J L : Bag m) (t : Split S J L) :
      min (EfxTwin.V f J) (EfxTwin.V f L) ≤ min (EfxTwin.V f U) (EfxTwin.V f W) :=
    k (J,L) (mem_filter.mpr ⟨mem_univ _,t⟩)
  have cut {A B : Bag m} (t : Split S A B)
      (l : min (EfxTwin.V f U) (EfxTwin.V f W) ≤ EfxTwin.V f A) : Pass f A B := by
    intro i hi
    by_contra! he
    have g : EfxTwin.V f A < EfxTwin.V f (insert i A) :=
      sm pf (ssubset_insert (disjoint_left.mp t.1.symm hi))
    exact (lt_min g he).not_ge ((top _ _ (t.move hi)).trans l)
  have lo := le_min_iff.mp ((le_min le_rfl h).trans (top X Y d))
  exact ⟨U,W,dd,lo.1,lo.2,cut dd (min_le_left _ _),cut dd.rev (min_le_right _ _)⟩

private lemma passSwap (p : Pass f P Q) (hx : x ∈ Q) (nz : z ∉ Q) (fx : f z ≤ f x) :
    Pass f P (insert z (Q.erase x)) := by
  intro t ht
  rcases mem_insert.mp ht with he | ht
  · subst t
    simpa [show z ∉ Q.erase x from fun h => nz (mem_erase.mp h).2] using p x hx
  obtain ⟨tx,tq⟩ := mem_erase.mp ht
  have pt := p t tq
  have nt : z ∉ Q.erase x := fun h => nz (mem_erase.mp h).2
  have tm : t ∈ insert z (Q.erase x) := mem_insert.mpr (.inr (mem_erase.mpr ⟨tx,tq⟩))
  unfold EfxTwin.V at pt ⊢
  rw [additive_valuation_erase_of_mem _ _ _ tm,show additive_valuation f (insert z (Q.erase x)) =
    additive_valuation f (Q.erase x) + f z from addItem f nt,
    additive_valuation_erase_of_mem _ _ _ hx]
  rw [additive_valuation_erase_of_mem _ _ _ tq] at pt
  linarith only [pt,fx]

private lemma chooseCut (pb : Pos b) (d : Disjoint P Q) (sub : P ∪ Q ⊆ R.erase z)
    (zr : z ∈ R) (xq : x ∈ Q) (fx : f z ≤ f x)
    (fp : EfxTwin.V f X + f x ≤ EfxTwin.V f P)
    (fq : EfxTwin.V f X + f x ≤ EfxTwin.V f Q) (pq : Pass f P Q) (qp : Pass f Q P)
    (tot : 2 * EfxTwin.V b Y + b x + b z ≤ EfxTwin.V b P + EfxTwin.V b Q) :
    Gain f b R X Y := by
  by_cases l : EfxTwin.V b Y + b z ≤ EfxTwin.V b Q
  · rcases le_total (EfxTwin.V b P) (EfxTwin.V b Q) with t|t
    · exact ⟨z,zr,P,Q,d,sub,pq,pass_le pb t,by linarith only [fp,fx],l⟩
    exact ⟨z,zr,Q,P,d.symm,by rwa [union_comm],qp,pass_le pb t,by linarith only [fq,fx],l.trans t⟩
  by_cases r : EfxTwin.V b Y + b z ≤ EfxTwin.V b P
  · exact ⟨z,zr,Q,P,d.symm,by rwa [union_comm],qp,pass_le pb ((le_of_not_ge l).trans r),
      by linarith only [fq,fx],r⟩
  have inc : ∀ i ∈ P ∪ Q, i ∈ R.erase z := fun _ h => sub h
  have nz : z ∉ Q := fun h => (mem_erase.mp (sub (mem_union_right _ h))).1 rfl
  have xr := mem_erase.mp (sub (mem_union_right _ xq))
  have nd : Disjoint P (insert z (Q.erase x)) := by
    simp only [disjoint_left,mem_union,mem_insert,mem_erase] at d inc ⊢
    grind
  have ns : P ∪ insert z (Q.erase x) ⊆ R.erase x := by
    intro t ht
    simp only [disjoint_left,mem_union,mem_insert,mem_erase] at d inc ht ⊢
    grind
  have v : EfxTwin.V b (insert z (Q.erase x)) = EfxTwin.V b Q - b x + b z := by
    rw [addItem b (show z ∉ Q.erase x from fun h => nz (mem_erase.mp h).2)]
    unfold EfxTwin.V
    rw [additive_valuation_erase_of_mem _ _ _ xq]
  refine ⟨x,xr.2,_,_,nd,ns,passSwap pq xq nz fx,pass_le pb ?_,fp,?_⟩
  · linarith only [v,tot,r]
  · linarith only [v,tot,r,l]

private lemma ordered (pf : Pos f) (pb : Pos b)
    (dis : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (fa : EfxTwin.V f Y ≤ EfxTwin.V f X) (bb : EfxTwin.V b X ≤ EfxTwin.V b Y)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (xr : x ∈ R \ (X ∪ Y)) (yr : y ∈ R \ (X ∪ Y)) (zr : z ∈ R \ (X ∪ Y))
    (fx : f z ≤ f x) (bx : b x ≤ b y) (bz : b z ≤ b y) :
    Gain f b R X Y := by
  by_cases l : EfxTwin.V f Y + f y ≤ EfxTwin.V f X + f x
  · exact place pf pb dis sub xy xz yz xr yr zr fx bz l (add_le_add bb bx)
  have fy : f x ≤ f y := by linarith only [l,fa]
  by_cases r : EfxTwin.V b X + b y ≤ EfxTwin.V b Y + b z
  · rcases le_total (b x) (b z) with t|t
    · exact place pf pb dis sub yz xy.symm xz.symm yr zr xr fy t
        (add_le_add fa (fx.trans fy)) r
    exact place pf pb dis sub xy.symm yz xz yr xr zr (fx.trans fy) t
      (add_le_add fa fy) (r.trans (by linarith only [t]))
  obtain ⟨d,s⟩ := placeSets dis sub xy xz yz xr yr zr
  have nx : x ∉ X := fun h => (mem_sdiff.mp xr).2 (mem_union_left _ h)
  have ny : y ∉ Y := fun h => (mem_sdiff.mp yr).2 (mem_union_right _ h)
  have cut : Split (insert x X ∪ insert y Y) (insert x X) (insert y Y) := ⟨d,rfl⟩
  have ord : EfxTwin.V f (insert x X) ≤ EfxTwin.V f (insert y Y) := by
    rw [addItem f nx,addItem f ny]
    exact le_of_not_ge l
  obtain ⟨P,Q,e,mP,mQ,hP,hQ⟩ := balancedAt pf cut ord
  rw [addItem f nx] at mP mQ
  have inc : P ∪ Q ⊆ R.erase z := by rw [e.2]; exact s
  have loc : x ∈ P ∪ Q := by rw [e.2]; exact mem_union_left _ (mem_insert_self _ _)
  have tot : 2 * EfxTwin.V b Y + b x + b z ≤ EfxTwin.V b P + EfxTwin.V b Q := by
    rw [e.sum b,← cut.sum b,addItem b nx,addItem b ny]
    linarith only [r]
  rcases mem_union.mp loc with h|h
  · exact chooseCut pb e.1.symm (by rw [union_comm]; exact inc) (mem_sdiff.mp zr).1 h
      fx mQ mP hQ hP (by rw [add_comm (EfxTwin.V b Q)]; exact tot)
  exact chooseCut pb e.1 inc (mem_sdiff.mp zr).1 h fx mP mQ hP hQ tot

lemma threeSpare {u : Rows m} {a b : I} {g h k : Fin m}
    (hu : ∀ i, Pos (u i)) (dis : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gh : g ≠ h) (gk : g ≠ k) (hk : h ≠ k)
    (gR : g ∈ R \ (X ∪ Y)) (hR : h ∈ R \ (X ∪ Y)) (kR : k ∈ R \ (X ∪ Y))
    (ha : EfxTwin.V (u a) Y ≤ EfxTwin.V (u a) X)
    (hb : EfxTwin.V (u b) X ≤ EfxTwin.V (u b) Y) :
    ∃ g ∈ R, ∃ U W : Bag m, Disjoint U W ∧ U ∪ W ⊆ R.erase g ∧
      Pass (u a) U W ∧ Pass (u b) W U ∧
      EfxTwin.V (u a) X + u a g ≤ EfxTwin.V (u a) U ∧
      EfxTwin.V (u b) Y + u b g ≤ EfxTwin.V (u b) W := by
  have best {x y z : Fin m} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (xr : x ∈ R \ (X ∪ Y)) (yr : y ∈ R \ (X ∪ Y)) (zr : z ∈ R \ (X ∪ Y))
      (bx : u b x ≤ u b y) (bz : u b z ≤ u b y) : Gain (u a) (u b) R X Y := by
    rcases le_total (u a z) (u a x) with t|t
    · exact ordered (hu a) (hu b) dis sub ha hb xy xz yz xr yr zr t bx bz
    exact ordered (hu a) (hu b) dis sub ha hb yz.symm xz.symm xy.symm zr yr xr t bz bx
  rcases le_total (u b g) (u b h) with l|l
  · rcases le_total (u b k) (u b h) with r|r
    · exact best gh gk hk gR hR kR l r
    exact best gk gh hk.symm gR kR hR (l.trans r) r
  rcases le_total (u b k) (u b g) with r|r
  · exact best gh.symm hk gk hR gR kR l r
  exact best gk gh hk.symm gR kR hR r (l.trans r)
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F L : I → ℝ} {R T X Y P Q J : Bag m} {a b c : I} {p q : Fin m}

def Support (u : Rows m) (R : Bag m) (L : I → ℝ) (a b : I) (P Q : Bag m) :=
  Split R P Q ∧ L a < EfxTwin.V (u a) P ∧ L b < EfxTwin.V (u b) Q ∧ Pass (u a) P Q ∧ Pass (u b) Q P

lemma Support.rev (s : Support u R L a b P Q) : Support u R L b a Q P :=
  ⟨s.1.rev,s.2.2.1,s.2.1,s.2.2.2.2,s.2.2.2.1⟩

def EndPair (u : Rows m) (R : Bag m) (L : I → ℝ) (a b c : I) :=
  ∃ X Y : Bag m, Disjoint X Y ∧ X ∪ Y ⊆ R ∧
    (R \ (X ∪ Y)).Nonempty ∧ (R \ (X ∪ Y)).card ≤ 2 ∧
    L c < EfxTwin.V (u c) X ∧ L b < EfxTwin.V (u b) Y ∧
    Pass (u c) X Y ∧ EfxTwin.V (u b) X ≤ EfxTwin.V (u b) Y ∧
    (∀ r ∈ X, EfxTwin.V (u a) (X.erase r) ≤ L a) ∧ (∀ r ∈ Y, EfxTwin.V (u a) (Y.erase r) ≤ L a)

structure Test (u : Rows m) (F L : I → ℝ) (R T : Bag m) : Prop where
  pos : ∀ i, Pos (u i)
  dt : Disjoint R T
  nw : ¬ Witness u F (R ∪ T)
  om : Omit u F R T
  floor : ∀ i, F i ≤ L i
  high : ∀ i, EfxTwin.V (u i) T ≤ L i

lemma eraseSplit (s : Split R P Q) (hp : p ∈ P) :
    Disjoint (P.erase p) Q ∧ P.erase p ∪ Q ⊆ R ∧ R \ (P.erase p ∪ Q) = {p} := by
  simp only [Split,disjoint_left,Finset.ext_iff, mem_erase, mem_sdiff, mem_union, mem_singleton,
    subset_iff] at s ⊢
  grind

lemma doubleSplit (s : Split R P Q) (hp : p ∈ P) (hq : q ∈ Q) :
    Disjoint (P.erase p) (Q.erase q) ∧ P.erase p ∪ Q.erase q ⊆ R ∧
      R \ (P.erase p ∪ Q.erase q) = {p,q} := by
  simp only [Split,disjoint_left,Finset.ext_iff,mem_erase,mem_sdiff,mem_union,mem_singleton,
    mem_insert,subset_iff] at s ⊢
  grind

lemma twoReject (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hp : p ∈ P) (j : L c < EfxTwin.V (u c) (P.erase p)) (jc : Pass (u c) (P.erase p) Q)
    (na : ¬ EndPair u R L b a c) (hq : q ∈ Q)
    (v : max (L a) (EfxTwin.V (u a) (P.erase p)) < EfxTwin.V (u a) (Q.erase q)) : False := by
  obtain ⟨xy,sub,sp⟩ := doubleSplit s.1 hp hq
  obtain ⟨l,h⟩ := max_lt_iff.mp v
  have f := pass_le (t.pos a) h.le
  have g := jc q hq
  have ca : Take u F c (P.erase p) (Q.erase q) :=
    ⟨(t.floor c).trans j.le,pass_le (t.pos c) g⟩
  have ac : Take u F a (Q.erase q) (P.erase p) := ⟨(t.floor a).trans l.le,f⟩
  have gg : p ∈ R \ (P.erase p ∪ Q.erase q) := by simp [sp]
  have hh : q ∈ R \ (P.erase p ∪ Q.erase q) := by simp [sp]
  have ne : p ≠ q := fun e => disjoint_left.mp s.1.1 hp (e.symm ▸ hq)
  have small (h1 : F b ≤ EfxTwin.V (u b) (P.erase p) ∨ F b ≤ EfxTwin.V (u b) (Q.erase q)) : False := by
    rcases le_total (EfxTwin.V (u b) (Q.erase q)) (EfxTwin.V (u b) (P.erase p)) with e|e
    · exact EfxTwoSpare.twoSpare t.pos t.dt t.nw t.om ⟨d.2.1.symm,d.2.2.symm,d.1⟩ xy sub ne gg hh ca ac
        ((t.high c).trans j.le) ((t.high a).trans l.le)
        ⟨h1.elim id (fun z => z.trans e),pass_le (t.pos b) e⟩
    · rw [union_comm] at sub gg hh
      exact EfxTwoSpare.twoSpare t.pos t.dt t.nw t.om ⟨d.2.1,d.1,d.2.2.symm⟩ xy.symm sub ne gg hh ac ca
        ((t.high a).trans l.le) ((t.high c).trans j.le)
        ⟨h1.elim (fun z => z.trans e) id,pass_le (t.pos b) e⟩
  have sz : (R \ (P.erase p ∪ Q.erase q)).card ≤ 2 := by rw [sp]; simp [ne]
  exact na ⟨_,_,xy,sub,⟨p,gg⟩,sz,j,l,ca.2,h.le,
    fun r _ => ((sm (t.pos b)).monotone (erase_subset r _)).trans
      ((le_of_not_ge fun e => small (.inl e)).trans (t.floor b)),
    fun r _ => ((sm (t.pos b)).monotone (erase_subset r _)).trans
      ((le_of_not_ge fun e => small (.inr e)).trans (t.floor b))⟩

lemma squeeze (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hp : p ∈ P) (j : L c < EfxTwin.V (u c) (P.erase p))
    (jc : Pass (u c) (P.erase p) Q)
    (na : ¬ EndPair u R L a b c) (nb : ¬ EndPair u R L b a c) :
    ∃ q ∈ P.erase p, max (L a) (EfxTwin.V (u a) Q) < EfxTwin.V (u a) ((P.erase p).erase q) := by
  obtain ⟨xy,sub,sp⟩ := eraseSplit s.1 hp
  have gg : p ∈ R \ (P.erase p ∪ Q) := by simp [sp]
  have sz : (R \ (P.erase p ∪ Q)).card ≤ 2 := by simp [sp]
  have v := s.2.2.2.2 p hp
  have ca : Take u F c (P.erase p) Q := ⟨(t.floor c).trans j.le,jc⟩
  have bq : Take u F b Q (P.erase p) :=
    ⟨(t.floor b).trans s.2.2.1.le,pass_le (t.pos b) v⟩
  have qsmall (r) (hr : r ∈ Q) :
      EfxTwin.V (u a) (Q.erase r) ≤ max (L a) (EfxTwin.V (u a) (P.erase p)) :=
    le_of_not_gt (twoReject t d s hp j jc nb hr)
  by_contra! fail
  have no (big : L a < EfxTwin.V (u a) (P.erase p)) (qq : L a < EfxTwin.V (u a) Q) : False := by
    have left : Take u F a (P.erase p) Q :=
      ⟨(t.floor a).trans big.le,fun x hx => (qsmall x hx).trans (max_le big.le le_rfl)⟩
    have right : Take u F a Q (P.erase p) :=
      ⟨(t.floor a).trans qq.le,fun x hx => (fail x hx).trans (max_le qq.le le_rfl)⟩
    exact EfxOneSpare.oneSpare t.pos t.dt t.nw t.om ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ xy sub gg ca bq
      (.inl left) (.inr left) (.inr right)
  apply na
  refine ⟨_,_,xy,sub,⟨p,gg⟩,sz,j,s.2.2.1,jc,v,?_,?_⟩
  · intro r hr
    by_contra! bad
    apply no (bad.trans_le ((sm (t.pos a)).monotone (erase_subset r _)))
    simpa using (bad.trans_le (fail r hr))
  · intro r hr
    by_contra! bad
    apply no _ (bad.trans_le ((sm (t.pos a)).monotone (erase_subset r _)))
    simpa using (bad.trans_le (qsmall r hr))

lemma smallOfSpare (t : Test u F L R T) (d : Apart a b c) {g h k : Fin m}
    (dis : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gh : g ≠ h) (gk : g ≠ k) (hk : h ≠ k)
    (gR : g ∈ R \ (X ∪ Y)) (hR : h ∈ R \ (X ∪ Y)) (kR : k ∈ R \ (X ∪ Y))
    (ha : EfxTwin.V (u a) Y ≤ EfxTwin.V (u a) X) (hb : EfxTwin.V (u b) X ≤ EfxTwin.V (u b) Y)
    (xa : L a ≤ EfxTwin.V (u a) X) (yb : L b ≤ EfxTwin.V (u b) Y) : False := by
  obtain ⟨z,hz,U,W,dis',sub',x,y,f,g'⟩ := threeSpare t.pos dis sub gh gk hk gR hR kR ha hb
  have gap : z ∉ T := disjoint_left.mp t.dt hz
  have high (i : I) (D Z : Bag m) (lo : L i ≤ EfxTwin.V (u i) D)
      (up : EfxTwin.V (u i) D + u i z ≤ EfxTwin.V (u i) Z) :
      F i ≤ EfxTwin.V (u i) Z ∧ Pass (u i) Z (insert z T) := by
    constructor
    · exact (t.floor i).trans (lo.trans ((le_add_of_nonneg_right (t.pos i z).le).trans up))
    apply pass_le (t.pos i)
    rw [addItem _ gap]
    exact (add_le_add ((t.high i).trans lo) le_rfl).trans up
  obtain ⟨af,ap⟩ := high a X U xa f
  obtain ⟨bf,bp⟩ := high b Y W yb g'
  have part := subset_erase.mp sub'
  exact t.om a b U W z d.1 dis' part.1 (mem_sdiff.mpr ⟨hz,part.2⟩) ⟨af,x⟩ ⟨bf,y⟩ ap bp
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F L : I → ℝ} {R T X Y P Q J : Bag m} {a b c : I} {p q : Fin m}

def Shift (u : Rows m) (R : Bag m) (L : I → ℝ) (a b : I) (P Q : Bag m) :=
  (∀ z ∈ Q, EfxTwin.V (u b) (Q.erase z) ≤ L b) ∧
  ∃ g ∈ P, Support u R L a b (P.erase g) (insert g Q) ∧
    ∃ h ∈ P.erase g, L a < EfxTwin.V (u a) ((P.erase g).erase h)

lemma cheaper (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hp : p ∈ P) (hq : q ∈ P.erase p) (lt : u a p ≤ u a q)
    (x : max (L a) (EfxTwin.V (u a) Q) < EfxTwin.V (u a) ((P.erase p).erase q)) :
    Shift u R L a b P Q := by
  let Y := (P.erase p).erase q
  have hsub : Y ⊆ P.erase p := erase_subset _ _
  have inc : Y ⊆ P := hsub.trans (erase_subset _ _)
  obtain ⟨qp,qq⟩ := mem_erase.mp hq
  have fresh := disjoint_left.mp s.1.1 hp
  have rt : p ∉ T := disjoint_left.mp t.dt (by rw [← s.1.2]; exact mem_union_left Q hp)
  have step (i : I) : EfxTwin.V (u i) (P.erase p) = EfxTwin.V (u i) Y + u i q := by
    rw [← addItem (u i) (show q ∉ Y from notMem_erase _ _)]
    simp [Y,hq]
  have v := max_lt_iff.mp x
  have l := v.1.trans_le ((sm (t.pos a)).monotone hsub)
  have tpass : EfxTwin.V (u a) (insert p T) ≤ EfxTwin.V (u a) (P.erase p) := by
    rw [addItem _ rt,step]
    exact add_le_add ((t.high a).trans v.1.le) lt
  have qpass : EfxTwin.V (u a) (insert p Q) ≤ EfxTwin.V (u a) (P.erase p) := by
    rw [addItem _ fresh,step]
    exact add_le_add v.2.le lt
  have small : EfxTwin.V (u b) Y < EfxTwin.V (u b) T := by
    obtain ⟨xy,sub,sp⟩ := eraseSplit s.1 hp
    have bad : EfxTwin.V (u b) Q < EfxTwin.V (u b) (insert p T) := by
      by_contra! good
      exact t.om a b _ _ p d.1 xy sub (by simp [sp])
        ⟨(t.floor a).trans l.le,pass_le (t.pos a)
          (((sm (t.pos a)).monotone (subset_insert _ _)).trans qpass)⟩
        ⟨(t.floor b).trans s.2.2.1.le,pass_le (t.pos b) (s.2.2.2.2 p hp)⟩
        (pass_le (t.pos a) tpass) (pass_le (t.pos b) good)
    have mix : P.erase q = insert p Y := by
      simp only [Y,Finset.ext_iff,mem_insert,mem_erase]
      grind
    have le := s.2.2.2.2 q qq
    rw [mix,addItem _ (show p ∉ Y by simp [Y])] at le
    rw [addItem _ rt] at bad
    exact lt_of_add_lt_add_right (le.trans_lt bad)
  constructor
  · intro z hz
    by_contra! bad
    have yn : Disjoint Y (Q.erase z) := (s.1.1.mono_left inc).mono_right (erase_subset _ _)
    have sub : Y ∪ Q.erase z ⊆ R := by
      rw [← s.1.2]
      exact union_subset_union inc (erase_subset _ _)
    have zp : p ≠ z := fun h => fresh (h.symm ▸ hz)
    have zq : q ≠ z := fun h => disjoint_left.mp s.1.1 qq (h.symm ▸ hz)
    have spare : R \ (Y ∪ Q.erase z) = {p,q,z} := by
      have cut := s.1
      simp only [Y,Split,disjoint_left,Finset.ext_iff,mem_erase,mem_sdiff,mem_union,mem_singleton,
        mem_insert] at cut ⊢
      grind
    exact smallOfSpare t d yn sub qp.symm zp zq (by simp [spare]) (by simp [spare]) (by simp [spare])
      (((sm (t.pos a)).monotone (erase_subset _ _)).trans v.2.le)
      (small.le.trans ((t.high b).trans bad.le)) v.1.le bad.le
  · have e := s.1.rev.move hp
    exact ⟨p,hp,⟨e.rev,l,s.2.2.1.trans_le ((sm (t.pos b)).monotone (subset_insert _ _)),
      pass_le (t.pos a) qpass,pass_shrink (t.pos b) s.2.2.2.2 (subset_insert _ _) (erase_subset _ _)⟩,
      q,hq,v.1⟩

lemma shift (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hp : p ∈ P) (j : L c < EfxTwin.V (u c) (P.erase p)) (jc : Pass (u c) (P.erase p) Q)
    (na : ¬ EndPair u R L a b c) (nb : ¬ EndPair u R L b a c) :
    Shift u R L a b P Q := by
  obtain ⟨q,hq,x⟩ := squeeze t d s hp j jc na nb
  rcases le_total (u a p) (u a q) with l|l
  · exact cheaper t d s hp hq l x
  obtain ⟨ne,mem⟩ := mem_erase.mp hq
  rw [erase_right_comm] at x
  exact cheaper t d s mem (mem_erase.mpr ⟨ne.symm,hp⟩) l x

noncomputable def score (f : Row m) (P Q : Bag m) :=
  max (price f ∅ P) (price f ∅ Q)
lemma score_swap (f : Row m) (P Q : Bag m) : score f Q P = score f P Q := max_comm _ _
lemma lt_price {f : Row m} {r : ℝ} (lr : EfxTwin.V f ∅ ≤ r) (k : r < price f ∅ P) :
    ∃ z ∈ P, r < EfxTwin.V f (P.erase z) := by
  by_contra! bad
  exact k.not_ge (priceLe lr bad)

lemma price_slide {f : Row m} (pf : Pos f) (hp : p ∈ P) (he : (P.erase p).Nonempty) :
    price f ∅ (P.erase p) < score f P Q := by
  have le := (erasePrice (f:=f) (T:=∅) hp).trans (le_max_left _ (price f ∅ Q))
  suffices price f ∅ (P.erase p) < EfxTwin.V f (P.erase p) from this.trans_le le
  unfold price
  rw [max'_lt_iff]
  intro y hy
  rcases mem_insert.mp hy with eq|img
  · rw [eq]
    exact sm pf (empty_ssubset.mpr he)
  obtain ⟨z,hz,rfl⟩ := mem_image.mp img
  exact sm pf (erase_ssubset hz)
end EfxSpare
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F L : I → ℝ} {R T X Y P Q : Bag m} {a b c : I}

lemma bestShift (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hi : L c < score (u c) P Q) (win : price (u c) ∅ Q ≤ price (u c) ∅ P)
    (na : ¬ EndPair u R L a b c) (nb : ¬ EndPair u R L b a c) :
    Shift u R L a b P Q := by
  have zero := ((sm (t.pos c)).monotone (empty_subset _)).trans (t.high c)
  rw [score,max_eq_left win] at hi
  obtain ⟨r,hr,mr⟩ := lt_price zero hi
  obtain ⟨p,hp,mp⟩ := P.exists_max_image (fun z => EfxTwin.V (u c) (P.erase z)) ⟨r,hr⟩
  have j := mr.trans_le (mp _ hr)
  have ju : price (u c) ∅ P ≤ EfxTwin.V (u c) (P.erase p) := priceLe (zero.trans j.le) mp
  exact shift t d s hp j (fun z hz => (erasePrice hz).trans (win.trans ju)) na nb

lemma lose (t : Test u F L R T) (d : Apart a b c) (s : Support u R L a b P Q)
    (hi : L c < score (u c) P Q) (win : price (u c) ∅ Q ≤ price (u c) ∅ P)
    (lo : ∀ X Y, Support u R L a b X Y → score (u c) P Q ≤ score (u c) X Y)
    (na : ¬ EndPair u R L a b c) (nb : ¬ EndPair u R L b a c) : False := by
  obtain ⟨_,g,hg,next,z,hz,large⟩ := bestShift t d s hi win na nb
  have low := lo _ _ next
  have dec := price_slide (Q:=Q) (t.pos c) hg ⟨z,hz⟩
  have other : price (u c) ∅ (P.erase g) ≤ price (u c) ∅ (insert g Q) := by
    rcases le_total (price (u c) ∅ (P.erase g)) (price (u c) ∅ (insert g Q)) with h|h
    · exact h
    unfold score at low
    rw [max_eq_left h] at low
    exact (dec.not_ge low).elim
  have up := hi.trans_le low
  rw [← score_swap] at up
  have eq := bestShift t (show Apart b a c from ⟨d.1.symm,d.2.2,d.2.1⟩) next.rev up other nb na
  exact large.not_ge (eq.1 z hz)
end EfxSpare

open EfxTwin EfxThreeFree EfxSpare Finset

theorem efx_spare_pair_reduction {m : ℕ} (u : Rows m) (F L : I → ℝ) (R T : Bag m)
    (a b c : I) (d : Apart a b c) (hu : ∀ i, Pos (u i)) (dt : Disjoint R T)
    (fl : ∀ i, F i ≤ L i) (hi : ∀ i, EfxTwin.V (u i) T ≤ L i) (om : Omit u F R T)
    (start : ∃ P Q, Support u R L a b P Q)
    (blocked : ∀ P Q, Support u R L a b P Q → L c < score (u c) P Q) :
    Witness u F (R ∪ T) ∨ EndPair u R L a b c ∨ EndPair u R L b a c := by
  classical
  by_contra! bad
  obtain ⟨nw,na,nb⟩ := bad
  have t : Test u F L R T := ⟨hu,dt,nw,om,fl,hi⟩
  let ok := univ.filter (fun z : Bag m × Bag m => Support u R L a b z.1 z.2)
  obtain ⟨X,Y,st⟩ := start
  obtain ⟨⟨P,Q⟩,e,k⟩ := ok.exists_min_image (fun z => score (u c) z.1 z.2)
    ⟨(X,Y),mem_filter.mpr ⟨mem_univ _,st⟩⟩
  have s : Support u R L a b P Q := (mem_filter.mp e).2
  have lo (D E) (h : Support u R L a b D E) : score (u c) P Q ≤ score (u c) D E :=
    k (D,E) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have top := blocked _ _ s
  rcases le_total (price (u c) ∅ Q) (price (u c) ∅ P) with win|win
  · exact lose t d s top win lo na nb
  rw [← score_swap] at top
  refine lose t (show Apart b a c from ⟨d.1.symm,d.2.2,d.2.1⟩) s.rev top win ?_ nb na
  intro D E h
  rw [score_swap (u c) P Q,score_swap (u c) E D]
  exact lo _ _ h.rev
