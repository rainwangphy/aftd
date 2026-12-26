import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsFavoriteCore
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite

/-!
# epmms_reverse_favorite_core

Topic: fair_division   Node: ffd45b9fa85f

Provenance: helper lemma. OP-3130, IN-2742. Two-voter step in the split-choice route, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Suppose a is trapped, approvals of b in the original pair have the reciprocal price bound and a insists on a hard partition when b divides outside Y. Let P,Q,R be hard for b outside X. If the price to a of R without Y is at most the larger half in every cut outside X and Y, the price of this part to b is below X. If X costs at most a quarter of the total to b, the favorite contains an item of Y dearer than its entire surplus over X.
-/

set_option maxHeartbeats 2500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve E3130.CorePrice
namespace E3130.CorePrice
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E P Q R S T X Y : Goods m}

lemma otherCut (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : hardAt u b P Q R X) (h : four C E X Y)
    (dj : Disjoint P C) (ae : takes u a E)
    (pr : prices u b a X Y) (yx : worth (u a) Y ≤ worth (u a) X)
    (ins : insists u b a Y) : worth (u b) C < worth (u b) X := by
  let T := (R ∪ Q) \ C
  have sub : C ⊆ R ∪ Q := by
    intro j hj
    have hp := d.1 j
    have hc := h j
    have hn := disjoint_right.mp dj hj
    simp only [mem_union]
    grind
  have base : four C T P X :=
    d.1.ab.bc.ab.replace disjoint_sdiff (union_sdiff_of_subset sub)
  by_contra! big
  have lp := (d.low hu e).le
  have small : worth (u b) T < worth (u b) X := by
    by_contra! z
    have dbl := upperPair hu e b base (lp.trans big) (lp.trans z) big z
    rw [show C ∪ T = R ∪ Q from union_sdiff_of_subset sub] at dbl
    exact d.2.2.2.2.2 dbl
  have bc := fourTop hu e b base (small.le.trans big) (lp.trans big) big
  have ac := pr.1 _ _ h bc
  obtain ⟨L,N,dis,eq,bl,bn⟩ :=
    upperPair hu e b base.cd.bc (small.le.trans big) small.le (lp.trans big) lp
  have p : four L N E Y := h.bc.replace dis eq
  have f := ins L N E p bl bn ae
  have le := f.low hu (swapIndex e)
  have ne := f.flip.low hu (swapIndex e)
  linarith only [yx,ac,le,ne,fourSum p (u a),fourSum h (u a)]
end E3130.CorePrice

theorem epmms_reverse_favorite_core {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y P Q R : Goods m) (ta : trapped u a X Y) (pr : prices u b a X Y)
    (ins : insists u b a Y) (d : hardAt u b P Q R X)
    (capR : ∀ C D, four C D X Y →
      worth (u a) (R \ Y) ≤ max (worth (u a) C) (worth (u a) D)) :
    worth (u b) (R \ Y) < worth (u b) X ∧
      (4 * worth (u b) X ≤ worth (u b) univ →
        ∃ j ∈ R ∩ Y, worth (u b) R - worth (u b) X < u b j) := by
  obtain ⟨A,B,t⟩ := ta.2.1
  have r : drawn u a X Y B A := ⟨t.1.ab,t.2.2,t.2.1⟩
  obtain ⟨_,_,_,_,_,yx,_⟩ := ta.1
  obtain ⟨C,D,k,xc,xd,mn⟩ :=
    balanced t.1 (u a) (ta.2.2.1 _ _ t).1 (ta.2.2.1 _ _ r).1
  let E := (C ∪ D) \ (R \ Y)
  have sc : R \ Y ⊆ C ∪ D := by
    intro j hj
    have w := k j
    have g := d.1 j
    simp only [mem_union,mem_sdiff] at hj ⊢
    grind
  have f : four (R \ Y) E X Y := k.replace disjoint_sdiff (union_sdiff_of_subset sc)
  have ae := residualBid hu k xc xd yx mn f (capR C D k)
  have low := otherCut hu e d f (d.1.bc.dj.mono_right sdiff_subset) ae pr yx ins
  refine ⟨low,fun total => ?_⟩
  by_contra! sm
  have tiny := light hu e d total inter_subset_left sm
  have tot := worth_add (u b) (show Disjoint (R \ Y) (R ∩ Y) from
    sdiff_disjoint.mono_right inter_subset_right)
  rw [sdiff_union_inter] at tot
  linarith only [fourSum d.1 (u b),d.low hu e,total,tot,tiny,low]
