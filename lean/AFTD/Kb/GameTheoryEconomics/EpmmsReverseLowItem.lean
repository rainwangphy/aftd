import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_reverse_low_item

Topic: fair_division   Node: 1ec3573ba207

Provenance: helper lemma. OP-3130, IN-2742. Two-voter step in the split-choice route, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

For four distinct indices and nonnegative valuations let A,B,X,Y be a partition. For voter b, A and B each reach X, and neither combined with X can be partitioned into two approved bundles. Suppose P,Q,R is a hard partition for b outside X with P,Q low. Then Y outside P contains an item costing strictly more than the total minus four times X plus the deficit of P below X.
-/

set_option maxHeartbeats 3000000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Reverse
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m}

lemma noSmallRest (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : four A B X Y) (xa : worth (u b) X ≤ worth (u b) A)
    (no : ¬double u b (A ∪ X)) (s : S ⊆ B ∪ Y)
    (small : worth (u b) S ≤ worth (u b) X) :
    worth (u b) X < worth (u b) ((B ∪ Y) \ S) := by
  by_contra! z
  have q : four A X S ((B ∪ Y) \ S) := by
    intro j
    have t := h j
    have r : j ∈ S → j ∈ B ∪ Y := @s j
    simp only [mem_union, mem_sdiff] at r ⊢
    grind
  exact no (upperPair hu e b q (small.trans xa) small (z.trans xa) z)

lemma residualLow (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : four A B X Y) (xa : worth (u b) X ≤ worth (u b) A)
    (no : ¬double u b (A ∪ X)) (hard : hardAt u b P Q R X) :
    worth (u b) (A \ P) < worth (u b) X := by
  have pl := hard.low hu e
  have r := noSmallRest hu e h xa no (S := (B ∪ Y) ∩ P)
    inter_subset_left ((worth_mon _ (hu b) inter_subset_right).trans pl.le)
  rw [sdiff_inter_self_left] at r
  by_contra! z
  have w : four (A \ P) ((B ∪ Y) \ P) P X := by
    intro j
    have t := h j
    have q := hard.1 j
    simp only [mem_union,mem_sdiff]
    grind
  apply hard.2.2.2.2.2
  have t : R ∪ Q = (A \ P) ∪ ((B ∪ Y) \ P) := by
    ext j
    have k := w j
    have f := hard.1 j
    simp only [mem_union]
    grind
  rw [t]
  exact upperPair hu e b w (pl.le.trans z) (pl.le.trans r.le) z r.le
end E3130.Reverse
open E3130.Reverse

theorem epmms_reverse_low_item {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y P Q R : Goods m) (p : four A B X Y)
    (xa : worth (u b) X ≤ worth (u b) A) (xb : worth (u b) X ≤ worth (u b) B)
    (na : ¬double u b (A ∪ X)) (nb : ¬double u b (B ∪ X))
    (d : hardAt u b P Q R X) :
    ∃ j ∈ Y \ P, excess (u b) X + (worth (u b) X - worth (u b) P) < u b j := by
  have za := residualLow hu e p xa na d
  have zb := residualLow hu e p.ab xb nb d
  have de : Disjoint (A \ P) (B \ P) := p.dj.mono sdiff_subset sdiff_subset
  have dw : Disjoint (A \ P) (Y \ P) := p.cd.bc.dj.mono sdiff_subset sdiff_subset
  have ew : Disjoint (B \ P) (Y \ P) := p.cd.ab.bc.dj.mono sdiff_subset sdiff_subset
  have eq := Turn.residual p d.1
  have sz := congrArg (worth (u b)) eq
  rw [worth_add _ (disjoint_union_left.mpr ⟨dw,ew⟩),worth_add _ de,worth_add _ d.1.ab.bc.dj] at sz
  have low := d.low hu e
  by_cases h : 2 * worth (u b) X < worth (u b) Q + worth (u b) R
  · by_contra! sm
    unfold excess at sm
    obtain ⟨L,M,dj,r,lx,mx⟩ := Turn.refill (x := worth (u b) X) (hu b) de dw ew
      (by linarith only [zb,sz,h]) (by linarith only [za,sz,h]) (by linarith only [sz,h])
      (fun j hj => by linarith only [sm j hj,sz,fourSum d.1 (u b)])
    rw [eq,union_comm Q R] at r
    apply d.2.2.2.2.2
    rw [← r]
    exact upperPair hu e b (d.1.ab.bc.ab.replace dj r) (low.le.trans lx) (low.le.trans mx) lx mx
  have big := noSmallRest hu e p xa na (S := (B ∪ Y) ∩ P)
    inter_subset_left ((worth_mon _ (hu b) inter_subset_right).trans low.le)
  rw [sdiff_inter_self_left,union_sdiff_distrib,worth_add _ ew] at big
  have poss : 0 < ∑ j ∈ Y \ P, u b j := show 0 < worth (u b) (Y \ P) by linarith only [big,zb]
  by_contra! sm
  apply poss.not_ge
  apply Finset.sum_nonpos
  intro j hj
  unfold excess at sm
  linarith only [h,fourSum d.1 (u b),sm j hj]
