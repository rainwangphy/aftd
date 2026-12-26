import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsReverseLowItem
import AFTD.Kb.GameTheoryEconomics.EpmmsNoReverseHard
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_reverse_item_margins

Topic: fair_division   Node: 1dc6a192ffb4

Provenance: helper lemma. OP-3130, IN-2742. Two-voter step in the split-choice route, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

For four distinct indices and nonnegative prices let A,B,X,Y partition the goods. For b, A and B reach X and neither combined with X can give two approvals. Suppose P,Q,R is a hard partition outside X with P,Q the two low parts. Then Y outside P contains one good worth strictly more than the deficit of P below X plus the largest of four margins, namely total minus four times X, X minus Y, A minus X and B minus X.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Reverse
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m}

noncomputable def target (v : Fin m → ℝ) (A X Y : Goods m) :=
  min (worth v X) (worth v A + worth v Y - worth v X)

lemma enoughRest (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : four A B X Y) (xb : worth (u b) X ≤ worth (u b) B)
    (no : ¬double u b (B ∪ X)) (s : S ⊆ A ∪ Y)
    (hi : target (u b) A X Y ≤ worth (u b) S) : worth (u b) X ≤ worth (u b) S := by
  rcases min_le_iff.mp hi with l | r
  · exact l
  have small := worth_diff (u b) s
  rw [worth_add _ h.cd.bc.dj] at small
  have t := noSmallRest hu e h.ab xb no (S := (A ∪ Y) \ S) sdiff_subset
    (by linarith only [r,small])
  exact t.le.trans (worth_mon _ (hu b) (by
    intro j hj
    simp only [mem_sdiff] at hj
    tauto))

lemma shiftLow (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (h : four A B X Y) (xa : worth (u b) X ≤ worth (u b) A)
    (xb : worth (u b) X ≤ worth (u b) B)
    (na : ¬double u b (A ∪ X)) (nb : ¬double u b (B ∪ X))
    (hard : hardAt u b P Q R X) :
    worth (u b) (A \ P) < target (u b) A X Y := by
  exact lt_of_not_ge fun z => (residualLow hu e h xa na hard).not_ge
    (enoughRest hu e h xb nb (sdiff_subset.trans subset_union_left) z)

lemma shiftPrice {v : Fin m → ℝ} (p : four A B X Y) :
    worth v univ - 3 * worth v X - target v A X Y - target v B X Y + worth v X =
      max (max (excess v X) (worth v X - worth v Y))
        (max (worth v A - worth v X) (worth v B - worth v X)) := by
  unfold target excess
  rw [fourSum p]
  simp only [min_def,max_def]
  split_ifs <;> linarith
end E3130.Reverse
open E3130.Reverse

theorem epmms_reverse_item_margins {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (A B X Y P Q R : Goods m) (p : four A B X Y)
    (xa : worth (u b) X ≤ worth (u b) A) (xb : worth (u b) X ≤ worth (u b) B)
    (na : ¬double u b (A ∪ X)) (nb : ¬double u b (B ∪ X))
    (d : hardAt u b P Q R X) :
    ∃ j ∈ Y \ P,
      max (max (excess (u b) X) (worth (u b) X - worth (u b) Y))
        (max (worth (u b) A - worth (u b) X) (worth (u b) B - worth (u b) X)) +
        (worth (u b) X - worth (u b) P) < u b j := by
  let v := u b
  let f := target v A X Y
  let g := target v B X Y
  let l := f - worth v (A \ P)
  let r := g - worth v (B \ P)
  let M := max (max (excess v X) (worth v X - worth v Y))
        (max (worth v A - worth v X) (worth v B - worth v X))
  let t := M + (worth v X - worth v P)
  have pos : 0 < t := add_pos_of_nonneg_of_pos
    (le_trans (sub_nonneg.mpr xa) ((le_max_left _ _).trans (le_max_right _ _)))
    (sub_pos.mpr (d.low hu e))
  have ll : 0 < l := sub_pos.mpr (shiftLow hu e p xa xb na nb d)
  have rr : 0 < r := sub_pos.mpr (shiftLow hu e p.ab xb xa nb na d)
  have de : Disjoint (A \ P) (B \ P) := p.dj.mono sdiff_subset sdiff_subset
  have dw : Disjoint (A \ P) (Y \ P) := p.cd.bc.dj.mono sdiff_subset sdiff_subset
  have ew : Disjoint (B \ P) (Y \ P) := p.cd.ab.bc.dj.mono sdiff_subset sdiff_subset
  have eq := Turn.residual p d.1
  have sz := congrArg (worth v) eq
  rw [worth_add _ (disjoint_union_left.mpr ⟨dw,ew⟩),worth_add _ de,worth_add _ d.1.ab.bc.dj] at sz
  have sum : worth v (Y \ P) = l + r + t := by
    unfold l r t M f g
    linarith only [sz,fourSum d.1 v,shiftPrice (v:=v) p]
  by_contra! no
  obtain ⟨L,s,la,_,lb,_⟩ := Fill.smallCut (hu b) pos no
    (a:=worth v (Y \ P) - r) (b:=worth v (Y \ P) - l)
    (by linarith only [ll,pos,sum]) (by linarith only [rr,pos,sum])
    (.inr (by linarith only [sum]))
  let K := (Y \ P) \ L
  have lcost : worth v X ≤ worth v ((A \ P) ∪ L) := by
    apply enoughRest hu e p xb nb (union_subset_union sdiff_subset (s.trans sdiff_subset))
    rw [worth_add _ (dw.mono_right s)]
    change f ≤ worth v (A \ P) + worth v L
    unfold l at lb
    linarith only [lb,worth_diff v s]
  have rcost : worth v X ≤ worth v ((B \ P) ∪ K) := by
    apply enoughRest hu e p.ab xa na (union_subset_union sdiff_subset (sdiff_subset.trans sdiff_subset))
    rw [worth_add _ (ew.mono_right (show K ⊆ Y \ P from sdiff_subset))]
    change g ≤ worth v (B \ P) + worth v ((Y \ P) \ L)
    unfold r at la
    linarith only [la,worth_diff v s]
  have dj : Disjoint ((A \ P) ∪ L) ((B \ P) ∪ K) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨de,dw.mono_right sdiff_subset⟩,
      disjoint_union_right.mpr ⟨(ew.mono_right s).symm,disjoint_sdiff⟩⟩
  have un : (A \ P) ∪ L ∪ ((B \ P) ∪ K) = R ∪ Q := by
    unfold K
    rw [union_union_union_comm,union_sdiff_of_subset s,eq,union_comm]
  have low := (d.low hu e).le
  apply d.2.2.2.2.2
  rw [← un]
  exact upperPair hu e b (d.1.ab.bc.ab.replace dj un) (low.trans lcost) (low.trans rcost) lcost rcost
