import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMinimalPair
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMustSplit
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_one_active_two_trims

Topic: fair_division   Node: 81ecb0cfd91e

Provenance: helper lemma. OP-7, IN-3967. Helper for the shared-seat obstruction in efx_one_active_shared_completion. Uses the forced rejection of arXiv:2612.45371, Lemma C.9(i), as proved in EfxSpare.lone, and a second trim after swapping outside goods.

Use the one-active hypotheses of efx_one_active_must_split. A witness is a partial EFX allocation of R and T at the floors where a helper weakly prefers her seat to a second seat that itself pays her floor and covers all deletions of the third seat in her eyes. Let i,j,k be distinct helpers, X,H disjoint parts of R with a spare p in R and x in X. Both i,j can afford X. Helper i values H at most at her floor and k values both seats at most at her floor. Helper j ranks H at least as high as X and X at least as high as T+p. Helper k can afford T+p. Let L be X with x replaced by p. Suppose j can afford L and values both L and T+x at most as highly as H. Then there is a witness or k values L below her floor.
-/

set_option maxHeartbeats 1000000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T P Q X Y H L W : Bag m} {a b c i j k : I} {x p g : Fin m}
/-- A compatible subset of T+p would let j at H witness toward X.
Take a cheapest subset paying k and delete once at i's demand. -/
lemma smallSwitch (h : ActiveData u F R T a b c) (d : Apart i j k)
    (nw : ¬ Witness u F (R ∪ T)) (xh : Disjoint X H) (sub : X ∪ H ⊆ R)
    (sp : p ∈ R \ (X ∪ H)) (ix : F i ≤ EfxTwin.V (u i) X) (jx : F j ≤ EfxTwin.V (u j) X)
    (low : EfxTwin.V (u i) H ≤ F i) (kx : EfxTwin.V (u k) X ≤ F k) (kh : EfxTwin.V (u k) H ≤ F k)
    (jh : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) H)
    (jp : EfxTwin.V (u j) (insert p T) ≤ EfxTwin.V (u j) X)
    (kp : F k ≤ EfxTwin.V (u k) (insert p T)) :
    ∃ W ⊆ T, EfxTwin.V (u i) X < EfxTwin.V (u i) (insert p W) ∧
      EfxTwin.V (u k) (insert p W) < F k := by
  classical
  obtain ⟨pr,pout⟩ := mem_sdiff.mp sp
  let ok (S : Bag m) := F k ≤ EfxTwin.V (u k) S
  obtain ⟨S,mem,minimal⟩ := ((insert p T).powerset.filter ok).exists_min_image card
    ⟨insert p T,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,kp⟩⟩
  obtain ⟨ss,paid⟩ := mem_filter.mp mem
  have st := mem_powerset.mp ss
  have miss : Disjoint (X ∪ H) S := (disjoint_insert_right.mpr
    ⟨pout,h.dt.mono_left sub⟩).mono_right st
  have big : ¬ Pass (u i) X S := by
    intro hits
    have all : H ∪ X ∪ S ⊆ R ∪ T := union_subset
      ((by rw [union_comm]; exact sub : H ∪ X ⊆ R).trans subset_union_left)
      (st.trans (insert_subset (mem_union_left _ pr) subset_union_right))
    exact nw ⟨j,i,k,H,X,S,⟨d.1.symm,d.2.2,d.2.1⟩,xh.symm,
      (disjoint_union_left.mp miss).2,(disjoint_union_left.mp miss).1,all,jh,
      ⟨jx,pass_le (h.pos j) (((sm (h.pos j)).monotone st).trans jp)⟩,
      ⟨ix,hits⟩,pass_le (h.pos i) (low.trans ix),
      ⟨paid,pass_le (h.pos k) (kx.trans paid)⟩,pass_le (h.pos k) (kh.trans paid)⟩
  unfold Pass at big
  push Not at big
  obtain ⟨t,ts,win⟩ := big
  have under : EfxTwin.V (u k) (S.erase t) < F k :=
    lt_of_not_ge fun yes => (card_erase_lt_of_mem ts).not_ge
      (minimal _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans st),yes⟩))
  have one := (erase_subset t S).trans st
  have two : (S.erase t).erase p ⊆ T := by
    intro l hl
    obtain ⟨ne,ml⟩ := mem_erase.mp hl
    exact (mem_insert.mp (one ml)).resolve_left ne
  have mp : p ∈ S.erase t := by
    by_contra np
    rw [erase_eq_of_notMem np] at two
    exact win.not_ge (((sm (h.pos i)).monotone two).trans ((h.higher i).trans ix))
  exact ⟨_,two,by rwa [insert_erase mp],by rwa [insert_erase mp]⟩

/-- In a nonenvying triple, it is enough that one rival pays j's floor. -/
lemma pickOther (hu : ∀ t, Pos (u t)) (d : Apart i j k)
    (hw : Disjoint H W) (hl : Disjoint H L) (wl : Disjoint W L)
    (all : H ∪ W ∪ L ⊆ R)
    (iw : F i ≤ EfxTwin.V (u i) W) (ih : EfxTwin.V (u i) H ≤ F i)
    (il : EfxTwin.V (u i) L ≤ F i) (kl : F k ≤ EfxTwin.V (u k) L)
    (kh : EfxTwin.V (u k) H ≤ F k) (kw : EfxTwin.V (u k) W ≤ F k)
    (jl : F j ≤ EfxTwin.V (u j) L) (jh : EfxTwin.V (u j) L ≤ EfxTwin.V (u j) H)
    (jw : EfxTwin.V (u j) W ≤ EfxTwin.V (u j) H) : Witness u F R := by
  rcases le_total (EfxTwin.V (u j) W) (EfxTwin.V (u j) L) with e|e
  · rw [union_assoc,union_comm W L,← union_assoc] at all
    exact ⟨j,k,i,H,L,W,⟨d.2.2,d.1.symm,d.2.1.symm⟩,hl,hw,wl.symm,all,jh,
      ⟨jl,pass_le (hu j) e⟩,⟨kl,pass_le (hu k) (kw.trans kl)⟩,pass_le (hu k) (kh.trans kl),
      ⟨iw,pass_le (hu i) (il.trans iw)⟩,pass_le (hu i) (ih.trans iw)⟩
  exact ⟨j,i,k,H,W,L,⟨d.1.symm,d.2.2,d.2.1⟩,hw,hl,wl,all,jw,
    ⟨jl.trans e,pass_le (hu j) e⟩,⟨iw,pass_le (hu i) (il.trans iw)⟩,pass_le (hu i) (ih.trans iw),
    ⟨kl,pass_le (hu k) (kw.trans kl)⟩,pass_le (hu k) (kh.trans kl)⟩

lemma changeOne {f : Row m} (xp : x ∈ X) (np : p ∉ X) (xw : x ∉ W) (pw : p ∉ W) :
    EfxTwin.V f (insert x W) + EfxTwin.V f (insert p (X.erase x)) =
    EfxTwin.V f (insert p W) + EfxTwin.V f X := by
  have eq : EfxTwin.V f X = f x + EfxTwin.V f (X.erase x) := by
    conv => lhs; rw [← insert_erase xp]
    exact sum_insert (notMem_erase _ _)
  rw [eq]
  unfold EfxTwin.V additive_valuation
  rw [sum_insert xw,sum_insert pw,sum_insert (show p ∉ X.erase x from fun e => np (mem_erase.mp e).2)]
  ring

end EfxSpare
open EfxSpare Finset EfxTwin EfxThreeFree

theorem efx_one_active_two_trims {m : ℕ} {u : Rows m} {F : I → ℝ}
    {R T X H : Bag m} {a b c i j k : I} {x p : Fin m}
    (h : ActiveData u F R T a b c) (d : Apart i j k)
    (xh : Disjoint X H) (sub : X ∪ H ⊆ R)
    (sp : p ∈ R \ (X ∪ H)) (xx : x ∈ X)
    (ix : F i ≤ EfxTwin.V (u i) X) (jx : F j ≤ EfxTwin.V (u j) X)
    (ih : EfxTwin.V (u i) H ≤ F i) (kx : EfxTwin.V (u k) X ≤ F k)
    (kh : EfxTwin.V (u k) H ≤ F k) (jh : EfxTwin.V (u j) X ≤ EfxTwin.V (u j) H)
    (jp : EfxTwin.V (u j) (insert p T) ≤ EfxTwin.V (u j) X)
    (kp : F k ≤ EfxTwin.V (u k) (insert p T))
    (jl : F j ≤ EfxTwin.V (u j) (insert p (X.erase x)))
    (jlh : EfxTwin.V (u j) (insert p (X.erase x)) ≤ EfxTwin.V (u j) H)
    (jxt : EfxTwin.V (u j) (insert x T) ≤ EfxTwin.V (u j) H) :
    Witness u F (R ∪ T) ∨ EfxTwin.V (u k) (insert p (X.erase x)) < F k := by
  by_cases nw : Witness u F (R ∪ T)
  · exact .inl nw
  right
  by_contra! kl
  let L := insert p (X.erase x)
  obtain ⟨pr,np⟩ := mem_sdiff.mp sp
  have px : p ∉ X := fun t => np (mem_union_left _ t)
  have ph : p ∉ H := fun t => np (mem_union_right _ t)
  have xr := sub (mem_union_left _ xx)
  have hr : H ⊆ R := subset_union_right.trans sub
  have lr : L ⊆ R := insert_subset pr ((erase_subset _ _).trans (subset_union_left.trans sub))
  have lh : Disjoint L H := disjoint_insert_left.mpr ⟨ph,xh.mono_left (erase_subset _ _)⟩
  have xl : x ∉ L := fun e => (mem_insert.mp e).elim (fun eq => px (eq ▸ xx)) (notMem_erase _ _)
  have xh' := disjoint_left.mp xh xx
  have left : x ∈ R \ (L ∪ H) := mem_sdiff.mpr ⟨xr,fun e => (mem_union.mp e).elim xl xh'⟩
  have il : EfxTwin.V (u i) L < F i := by
    by_contra! hi
    exact lone h.pos h.dt nw h.omission (show Apart i k j from ⟨d.2.1,d.1,d.2.2.symm⟩)
      lh (union_subset lr hr) left ⟨hi,pass_le (h.pos i) (ih.trans hi)⟩
      ⟨kl,pass_le (h.pos k) (kh.trans kl)⟩
      ⟨jl.trans jlh,pass_le (h.pos j) jlh⟩ (pass_le (h.pos j) jxt)
  obtain ⟨W,wt,better,cheap⟩ := smallSwitch h d nw xh sub sp ix jx ih kx kh jh jp kp
  have xw : x ∉ W := fun e => disjoint_left.mp h.dt xr (wt e)
  have pw : p ∉ W := fun e => disjoint_left.mp h.dt pr (wt e)
  have ie := changeOne (f:=u i) xx px xw pw
  have ke := changeOne (f:=u k) xx px xw pw
  have iw : F i ≤ EfxTwin.V (u i) (insert x W) := by
    dsimp [L] at il
    linarith only [ie,ix,il,better]
  have kw : EfxTwin.V (u k) (insert x W) ≤ F k := by
    linarith only [ke,kx,kl,cheap]
  have hw : Disjoint H (insert x W) := disjoint_insert_right.mpr ⟨xh',h.dt.mono hr wt⟩
  have wl : Disjoint (insert x W) L := disjoint_insert_left.mpr ⟨xl,(h.dt.mono lr wt).symm⟩
  have xm : insert x W ⊆ R ∪ T := insert_subset (mem_union_left _ xr) (wt.trans subset_union_right)
  have jw := ((sm (h.pos j)).monotone (insert_subset_insert x wt)).trans jxt
  exact nw (pickOther h.pos d hw lh.symm wl (union_subset (union_subset (hr.trans subset_union_left)
    xm) (lr.trans subset_union_left)) iw ih il.le kl kh kw jl jlh jw)
