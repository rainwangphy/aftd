import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedCommonPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction

/-!
# epmms_sorted_reserve_price

Topic: fair_division   Node: 9ad7f00754a1

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

For four indexed voters and nonnegative additive valuations, assume the same sorted regions, two traps, reciprocal prices and one-way insistence by b against a outside X. For any T contained in Y with a b-most valuable member g of T, where T minus g costs b at least three times each item in Y outside T, and any positive upper bound δ on a-prices of individual goods in Y, the total a-price minus four times the a-price of X is strictly less than four times the a-price of T plus 14δ.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins E3130.Fill

theorem epmms_sorted_reserve_price {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (T : Goods m) (g : Fin m) (top : Top (u b) Y T g)
    (δ : ℝ) (pos : 0 < δ) (small : ∀ j ∈ Y, u a j ≤ δ) :
    excess (u a) X < 4 * worth (u a) T + 14 * δ := by
  by_contra! bad
  obtain ⟨_,_,_,_,_,_,dj,yx,_⟩ := together hu e o ta tb ab
  apply epmms_sorted_reserve_obstruction u hu a b c i e X Y o ta tb ab ba h T g top
  intro D E F p da ea fa
  let l := (worth (u a) univ + 2*δ)/4
  have zero : 0 ≤ worth (u a) T := by
    simpa [worth,additive_valuation] using worth_mon _ (hu a) (empty_subset T)
  unfold excess at bad
  have xx : worth (u a) X ≤ l := by dsimp [l]; linarith only [bad,pos,zero]
  have dx := da.le.trans (yx.trans xx)
  have ex := ea.le.trans (yx.trans xx)
  have fx := fa.le.trans (yx.trans xx)
  have enough : worth (u a) univ + 2*δ ≤ 4*l := by dsimp [l]; linarith
  have total := fourSum p (u a)
  rw [worth_add _ dj] at total
  obtain ⟨U,V,W,v,d1,d2,d3,ur,vs,wt⟩ :=
    distribute (Y:=Y \ T) (hu a) pos (fun j hj => small j (mem_sdiff.mp hj).1)
      (sub_nonneg.mpr dx) (sub_nonneg.mpr ex) (sub_nonneg.mpr fx)
      (by dsimp [l]; linarith only [total,bad,worth_diff (u a) top.sub])
  have vu : U ⊆ Y \ T := v ▸ subset_union_left.trans subset_union_left
  have vv : V ⊆ Y \ T := v ▸ subset_union_right.trans subset_union_left
  have vw : W ⊆ Y \ T := v ▸ subset_union_right
  have su := vu.trans sdiff_subset
  have sv := vv.trans sdiff_subset
  have sw := vw.trans sdiff_subset
  have ap := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p dj dx ex fx xx enough) pos small su ur
  have aq := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p.ab dj ex dx fx xx enough) pos small sv vs
  have ar := useQuote (u:=u) (k:=a) (hu a) (budget (hu a) p.bc.ab dj fx dx ex xx enough) pos small sw wt
  have minus (I J : Goods m) (ih : Disjoint I Y) (sj : J ⊆ Y) : (I ∪ J) \ Y = I := by
    ext z
    have n : z ∈ I → z ∉ Y := fun r => disjoint_left.mp ih r
    have f : z ∈ J → z ∈ Y := @sj z
    simp only [mem_sdiff,mem_union]
    tauto
  refine ⟨_,_,_,⟨?_,dj.mono_right top.sub,ap,aq,ar⟩,
    minus _ _ (disjoint_union_right.mp p.cd.bc.dj).2 su,
    minus _ _ (disjoint_union_right.mp p.ab.cd.bc.dj).2 sv,
    minus _ _ (disjoint_union_right.mp p.bc.ab.cd.bc.dj).2 sw⟩
  intro j
  have b0 := p j
  have b1 := Finset.ext_iff.mp v j
  have b2 : j ∈ U → j ∉ V := fun z => disjoint_left.mp d1 z
  have b3 : j ∈ U → j ∉ W := fun z => disjoint_left.mp d2 z
  have b4 : j ∈ V → j ∉ W := fun z => disjoint_left.mp d3 z
  have b5 : j ∈ T → j ∈ Y := @top.sub j
  have b6 : j ∈ X → j ∉ Y := fun z => disjoint_left.mp dj z
  simp only [mem_union,mem_sdiff] at b0 b1 ⊢
  grind
