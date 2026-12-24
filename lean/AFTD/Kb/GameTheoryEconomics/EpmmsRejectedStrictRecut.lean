import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairSeparated
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_rejected_strict_recut

Topic: fair_division   Node: 93aaaba2da0d

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

For any trapped voter a with nonnegative prices and four distinct indices, there is a rejected set Z disjoint from Y and strictly more valuable to a than X such that the complement of Y and Z has a division into three parts each worth strictly less than Y to a.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

open E3130.SortedBins
def recutRejection (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (X Y Z : Goods m) :=
  worth (u a) X < worth (u a) Z ∧ ¬ takes u a Z ∧ Disjoint Z Y ∧
    ∃ D E F, four D E F (Z ∪ Y) ∧
      worth (u a) D < worth (u a) Y ∧ worth (u a) E < worth (u a) Y ∧
      worth (u a) F < worth (u a) Y

lemma packOff {v : Fin m → ℝ} (nn : ∀ g, 0 ≤ v g)
    (p : four A B Z Y) (ha : worth v Y < worth v A) (hb : worth v Y < worth v B)
    (u0 : lowGap v (worth v Y) (A ∪ B) U) (v0 : lowGap v (worth v Y) (A ∪ B) V)
    (sum : worth v (A ∩ U) + worth v (B ∩ V) < worth v Y) :
    ∃ D E F, four D E F (Z ∪ Y) ∧ worth v D < worth v Y ∧
      worth v E < worth v Y ∧ worth v F < worth v Y := by
  have da := u0.jump (A \ U) (sdiff_subset.trans subset_union_left) sdiff_disjoint
  have db := v0.jump (B \ V) (sdiff_subset.trans subset_union_right) sdiff_disjoint
  rw [worth_add _ p.dj] at da db
  have a := worth_mon _ nn (show A \ U ⊆ A from sdiff_subset)
  have b := worth_mon _ nn (show B \ V ⊆ B from sdiff_subset)
  refine ⟨A \ U, B \ V,(A ∩ U) ∪ (B ∩ V),?_,da.resolve_right (by linarith only [a,hb]),
    db.resolve_right (by linarith only [b,ha]),?_⟩
  · intro j
    have z := p j
    simp only [mem_union,mem_inter,mem_sdiff]
    grind
  rwa [worth_add _ (p.dj.mono inter_subset_left inter_subset_left)]

lemma makeFresh (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (p : four A B Z Y) (ha : worth (u a) X < worth (u a) A)
    (hb : worth (u a) X < worth (u a) B) (hz : worth (u a) X < worth (u a) Z)
    (yx : worth (u a) Y ≤ worth (u a) X) (d : hardAt u a U V W Y)
    (reject : ¬ takes u a Z) : recutRejection u a X Y Z := by
  refine ⟨hz,reject,p.bc.ab.cd.bc.dj,?_⟩
  have l := gapOf nn (swapIndex e) p (yx.trans hz.le) d
  have r := gapOf nn (swapIndex e) p (yx.trans hz.le) d.flip
  have cheap (C : Goods m) (t : lowGap (u a) (worth (u a) Y) (A ∪ B) C) :
      worth (u a) (A ∩ C) + worth (u a) (B ∩ C) < worth (u a) Y := by
    rw [← worth_add _ (p.dj.mono inter_subset_left inter_subset_left)]
    exact (worth_mon _ (nn a) (union_subset inter_subset_right inter_subset_right)).trans_lt t.low
  by_cases w : worth (u a) (A ∩ U) + worth (u a) (B ∩ V) < worth (u a) Y
  · exact packOff (nn a) p (yx.trans_lt ha) (yx.trans_lt hb) l r w
  exact packOff (nn a) p (yx.trans_lt ha) (yx.trans_lt hb) r l
    (by linarith only [w,cheap U l,cheap V r])

lemma cutFresh (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (p : four A B X Y) (hb : worth (u a) X < worth (u a) B)
    (yx : worth (u a) Y ≤ worth (u a) X) (d : hardAt u a U V W Y)
    (bad : ¬ ok (u a) X A) (no : ¬ double u a (A ∪ X)) :
    ∃ Z, recutRejection u a X Y Z := by
  obtain ⟨L,M,dj,eq,l,r,_⟩ := improve p.bc.ab.dj bad le_rfl le_rfl
  have parts := p.bc.ab.replace dj eq
  by_cases hl : takes u a L
  · have reject : ¬ takes u a M := fun hm =>
      no ⟨L,M,dj,eq.trans (union_comm _ _),hl,hm⟩
    exact ⟨M,makeFresh nn e parts.bc l.1 hb r.1 yx d reject⟩
  exact ⟨L,makeFresh nn e parts.ab.bc r.1 hb l.1 yx d hl⟩

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins

theorem epmms_rejected_strict_recut {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (ta : trapped u a X Y) : ∃ Z, recutRejection u a X Y Z := by
  obtain ⟨_,_,_,nx,_,yx,_,_,⟨U,V,W,d⟩,_⟩ := ta.1
  obtain ⟨A,B,r⟩ := ta.2.1
  have s : drawn u a X Y B A := ⟨r.1.ab,r.2.2,r.2.1⟩
  obtain ⟨ha,na,_⟩ := ta.2.2.1 _ _ r
  obtain ⟨hb,nb,_⟩ := ta.2.2.1 _ _ s
  by_cases yes : ok (u a) X A
  · exact cutFresh hu e s.1 ha yx d (fun h => nx (bid (hu a) r.1 yx yes h)) nb
  exact cutFresh hu e r.1 hb yx d yes na
