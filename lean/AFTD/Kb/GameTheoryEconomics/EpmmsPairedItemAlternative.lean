import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsReverseLowItem
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairSeparated
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite

/-!
# epmms_paired_item_alternative

Topic: fair_division   Node: 148f45dfbc30

Provenance: helper lemma. OP-3130, IN-2742. Two-voter step in the split-choice route, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

For two trapped voters with common rankings within each region, reciprocal prices in the stated direction and the paired demand at X, let each excess be the total value minus four times X. Either some good of Y exceeds half the first excess in the first valuation or some good of Y exceeds the entire second excess in the second valuation.
-/

set_option maxHeartbeats 3000000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
open E3130.SortedBins

namespace E3130.Reverse
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m}

lemma evenRoom {v : Fin m → ℝ} {δ : ℝ} (p : four P Q R X)
    (ld : evenLoad v X P Q R δ) (pos : 0 ≤ δ) (room : 2*δ ≤ excess v X) :
    worth v X ≤ worth v P := by
  by_contra! h
  have step (D : Goods m) (hd : D ∈ [P,Q,R]) : worth v D ≤ worth v X + δ := by
    rcases lt_or_ge (worth v X) (worth v D) with hi|lo
    · exact (ld D hd hi P (by simp)).trans (add_le_add_left h.le _)
    linarith only [lo,pos]
  unfold excess at room
  linarith only [h,room,fourSum p v,step Q (by simp),step R (by simp)]

lemma tripleBig (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (tb : trapped u b X Y) (ins : insists u a b X)
    (p : four P Q R X)
    (xp : worth (u a) X ≤ worth (u a) P) (xq : worth (u a) X ≤ worth (u a) Q)
    (xr : worth (u a) X ≤ worth (u a) R) :
    ∃ j ∈ Y, excess (u b) X < u b j := by
  obtain ⟨A,B,d⟩ := tb.2.1
  obtain ⟨xa,na,_⟩ := tb.2.2.1 A B d
  obtain ⟨xb,nb,_⟩ := tb.2.2.1 B A ⟨d.1.ab,d.2.2,d.2.1⟩
  have final {D E F} (hard : hardAt u b D E F X) : ∃ j ∈ Y, excess (u b) X < u b j := by
    obtain ⟨j,hj,g⟩ := epmms_reverse_low_item u hu a b c i e A B X Y D E F d.1 xa.le xb.le na nb hard
    exact ⟨j,(mem_sdiff.mp hj).1,by linarith only [g,hard.low hu e]⟩
  obtain ⟨_,_,_,nx,_⟩ := tb.1
  obtain ⟨L,M,N,f,l,r,s⟩ := upperThree hu e a p xp xq xr
  rcases commonForce hu e ins nx f l r s with h|h|h <;> exact final h
end E3130.Reverse
open E3130.Reverse

theorem epmms_paired_item_alternative {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (price : E3130.Obstacle.prices u a b X Y) (ins : insists u a b X) :
    (∃ j ∈ Y, excess (u a) X < 2 * u a j) ∨ (∃ j ∈ Y, excess (u b) X < u b j) := by
  obtain ⟨D,E,F,p,⟨da,ea,fa⟩,_,dj,yx,_⟩ := together hu e o ta tb price
  by_cases h : ∃ j ∈ Y, excess (u a) X < 2 * u a j
  · exact .inl h
  push Not at h
  have pos : 0 ≤ excess (u a) X / 2 := by
    have hn : Y.Nonempty := by
      by_contra! z
      rw [z] at da
      exact da.not_ge (worth_mon _ (hu a) (empty_subset _))
    obtain ⟨j,hj⟩ := hn
    linarith only [hu a j,h j hj]
  have small : ∀ j ∈ Y, u a j ≤ excess (u a) X / 2 := fun j hj => by linarith only [h j hj]
  obtain ⟨P,Q,R,f,ld,_⟩ := balance (hu a) small p dj (da.le.trans yx)
    (ea.le.trans yx) (fa.le.trans yx)
  exact .inr (tripleBig hu e tb ins f (evenRoom f ld pos (by linarith))
    (evenRoom f.ab ld.ab pos (by linarith)) (evenRoom f.bc.ab ld.bc.ab pos (by linarith)))
