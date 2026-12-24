import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsRejectedStrictRecut
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairSeparated
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReserveObstruction

/-!
# epmms_one_separated_exclusion

Topic: fair_division   Node: d6e6e611b102

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

For four distinct indices and nonnegative additive valuations, the two traps, reciprocal prices, common rankings inside X, Y and their complement, and insistence by b against a outside X are incompatible with a positive price step for a bounding every single item of Y. Only a must have all distinct bundle prices separated by that step. No price step is required for b.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

open E3130.SortedBins
lemma smallPick {v w : Fin m → ℝ} (pos : 0 < δ) (s : ∀ j ∈ Y, v j ≤ δ)
    (n : Y.Nonempty) : ∃ T g, Guard w Y T g ∧ worth v T ≤ 2 * δ := by
  obtain ⟨j,jy,big⟩ := Y.exists_max_image w n
  by_cases k : (Y \ {j}).Nonempty
  · obtain ⟨r,rg,cap⟩ := (Y \ {j}).exists_max_image w k
    have rj : r ≠ j := by simpa using (mem_sdiff.mp rg).2
    have ry := (mem_sdiff.mp rg).1
    have z : ({r,j} : Goods m) ⊆ Y := insert_subset_iff.mpr ⟨ry,singleton_subset_iff.mpr jy⟩
    refine ⟨_,j,⟨z,by simp,fun i m => big i (z m),?_⟩,?_⟩
    · intro l ml
      rw [show ({r,j} : Goods m) \ {j} = {r} by ext; simp <;> grind,priceOne]
      apply cap
      simp only [mem_sdiff,mem_insert,mem_singleton] at ml ⊢
      tauto
    rw [priceTwo _ rj]
    linarith only [s j jy,s r ry]
  refine ⟨{j},j,⟨singleton_subset_iff.mpr jy,by simp,fun i m => big i ((singleton_subset_iff.mpr jy) m),fun l ml => (k ⟨l,ml⟩).elim⟩,?_⟩
  rw [priceOne]
  linarith only [s j jy,pos]

lemma ampleAccept (nn : ∀ k j, 0 ≤ u k j)
    (l : separated (u a) δ) (pos : 0 < δ) (p : four P Q R Z)
    (bal : evenLoad (u a) Z P Q R δ) (cost : worth (u a) Z ≤ worth (u a) X + 2 * δ)
    (mass : 7 * δ ≤ excess (u a) X) : takes u a P := by
  have bound (C : Goods m) (k : C ∈ [P,Q,R]) :
      worth (u a) C ≤ worth (u a) Z ∨ worth (u a) C ≤ worth (u a) P + δ :=
    or_iff_not_imp_left.mpr (fun z => bal C k (not_le.mp z) P (by simp))
  have left := bound Q (by simp)
  have right := bound R (by simp)
  have bigger : worth (u a) X < worth (u a) P := by
    by_contra! z
    unfold excess at mass
    rcases left with h|h <;> rcases right with k|k <;>
      linarith only [mass,z,pos,h,k,cost,fourSum p (u a)]
  have z := l X P bigger
  have ht : worth (u a) Z ≤ worth (u a) P + δ := by linarith only [cost,z]
  have hp := quotaOk l p.dj (left.elim (fun h => h.trans ht) id)
  have hq := quotaOk l p.bc.dj (right.elim (fun h => h.trans ht) id)
  have hr := quotaOk l p.cd.bc.dj ht
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  refine ⟨_,e.tabPart p,0,by simp [tab],?_⟩
  intro j
  fin_cases j
  · simpa [tab] using own _ (nn a) P
  · simpa [tab] using hp
  · simpa [tab] using hq
  simpa [tab] using hr

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins

theorem epmms_one_separated_exclusion {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (δ : ℝ) (pos : 0 < δ) (small : ∀ j ∈ Y, u a j ≤ δ)
    (step : separated (u a) δ) : False := by
  obtain ⟨Z,hz,nz,zy,J,K,L,v,jk,kk,lk⟩ := epmms_rejected_strict_recut u hu a b c i e X Y ta
  obtain ⟨_,_,_,_,_,_,xy,yx,_⟩ := together hu e o ta tb ab
  have room := separatedRoom hu step pos nz v zy small jk kk lk (yx.trans hz.le)
  have mass : 7 * δ ≤ excess (u a) X := by
    unfold excess at room ⊢
    linarith only [step X Z hz,room]
  have n : Y.Nonempty := by
    have zero := worth_mon _ (hu a) (empty_subset J)
    by_contra! r
    rw [r] at jk
    exact jk.not_ge zero
  obtain ⟨T,g,top,cheap⟩ := smallPick (w:=u b) pos small n
  apply epmms_two_reserve_obstruction u hu a b c i e X Y o ta tb ab ba h T g top
  intro D E F p da ea fa
  have union : X ∪ T ∪ (Y \ T) = X ∪ Y := by
    rw [union_assoc,union_sdiff_of_subset top.sub]
  have dj : Disjoint (X ∪ T) (Y \ T) :=
    disjoint_union_left.mpr ⟨xy.mono_right sdiff_subset,disjoint_sdiff⟩
  have t := xy.mono_right top.sub
  have bound := yx.trans (worth_mon _ (hu a) (show X ⊆ X ∪ T from subset_union_left))
  have cap : worth (u a) (X ∪ T) ≤ worth (u a) X + 2 * δ := by
    rw [worth_add _ t]
    linarith only [cheap]
  obtain ⟨P,Q,R,w,s,d1,d2,d3⟩ := balance (Y:=Y \ T) (nn:=hu a)
    (δ:=δ) (fun j hj => small j (mem_sdiff.mp hj).1) (D:=D) (E:=E) (F:=F)
    (by rwa [union]) dj (da.le.trans bound) (ea.le.trans bound) (fa.le.trans bound)
  refine ⟨P,Q,R,⟨w,t,ampleAccept hu step pos w s cap mass,
    ampleAccept hu step pos w.ab s.ab cap mass,ampleAccept hu step pos w.bc.ab s.bc.ab cap mass⟩,
    ?_,?_,?_⟩
  all_goals
    ext j
    have old := p j
    have new := w j
    have x1 : j ∈ P \ (Y \ T) → j ∈ D := @d1 j
    have x2 : j ∈ Q \ (Y \ T) → j ∈ E := @d2 j
    have x3 : j ∈ R \ (Y \ T) → j ∈ F := @d3 j
    have z : j ∈ T → j ∈ Y := @top.sub j
    simp only [mem_union,mem_sdiff] at old new x1 x2 x3 ⊢
    grind
