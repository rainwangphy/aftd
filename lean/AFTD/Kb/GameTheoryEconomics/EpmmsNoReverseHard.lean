import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# epmms_no_reverse_hard

Topic: fair_division   Node: 8aac65fec85b

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Let A,B,X,Y partition all goods. A voter values X at least at Y, each of A and B together with Y at least at twice X, and each single item in Y at most at the excess of A+B+Y over three times X. This voter has no hard partition with X fixed.
-/

set_option maxHeartbeats 2500000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Turn
variable {m : ℕ} {v : Fin m → ℝ} {D E W P Q R A B X Y : Goods m}
  {x : ℝ}

lemma refill (hv : ∀ j, 0 ≤ v j) (de : Disjoint D E)
    (dw : Disjoint D W) (ew : Disjoint E W)
    (dx : x ≤ worth v D + worth v W) (ex : x ≤ worth v E + worth v W)
    (total : 2*x < worth v D + worth v E + worth v W)
    (fine : ∀ g ∈ W, v g ≤ worth v D + worth v E + worth v W - 2*x) :
    ∃ L M, Disjoint L M ∧ L ∪ M = D ∪ E ∪ W ∧ x ≤ worth v L ∧ x ≤ worth v M := by
  obtain ⟨H,hw,h1,_,h2,_⟩ := Fill.smallCut hv (sub_pos.mpr total) fine
    (sub_nonneg.mpr ex) (sub_nonneg.mpr dx) (.inr (by linarith))
  have ds : Disjoint D (W \ H) := dw.mono_right sdiff_subset
  have eh : Disjoint E H := ew.mono_right hw
  have hs : Disjoint H (W \ H) := disjoint_sdiff
  refine ⟨D ∪ H,E ∪ (W \ H),disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨de,ds⟩,disjoint_union_right.mpr ⟨eh.symm,hs⟩⟩,?_,?_,?_⟩
  · rw [union_union_union_comm,union_sdiff_of_subset hw]
  · rw [worth_add _ (dw.mono_right hw)]
    linarith [worth_diff v hw]
  rw [worth_add _ (ew.mono_right sdiff_subset)]
  linarith [worth_diff v hw]

def fineSide (v : Fin m → ℝ) (A B X Y : Goods m) :=
  2 * worth v X ≤ worth v A + worth v Y ∧
  2 * worth v X ≤ worth v B + worth v Y ∧
  ∀ g ∈ Y, v g ≤ worth v A + worth v B + worth v Y - 3 * worth v X

lemma residual (h : four A B X Y) (z : four P Q R X) :
    A \ P ∪ (B \ P) ∪ (Y \ P) = Q ∪ R := by
  ext g
  have h1 := h g
  have h2 := z g
  simp only [mem_union,mem_sdiff]
  grind

lemma enough (hv : ∀ j, 0 ≤ v j) (h : four A B X Y) (z : four P Q R X)
    (yx : worth v Y ≤ worth v X) (small : worth v P < worth v X) (fit : fineSide v A B X Y) :
    ∃ L M, Disjoint L M ∧ L ∪ M = Q ∪ R ∧ worth v X ≤ worth v L ∧ worth v X ≤ worth v M := by
  have de : Disjoint (A \ P) (B \ P) := (h.dj.mono_left sdiff_subset).mono_right sdiff_subset
  have dw : Disjoint (A \ P) (Y \ P) := (h.cd.bc.dj.mono_left sdiff_subset).mono_right sdiff_subset
  have ew : Disjoint (B \ P) (Y \ P) := (h.cd.ab.bc.dj.mono_left sdiff_subset).mono_right sdiff_subset
  have du := disjoint_union_left.mpr ⟨dw,ew⟩
  have s := congrArg (worth v) (eqRest h.cd z)
  rw [sum3 h.cd,sum3 z] at s
  have eq := residual h z
  have t := congrArg (worth v) eq
  rw [worth_add _ du,worth_add _ de,worth_add _ z.ab.bc.dj] at t
  have ma := worth_mon v hv (show A \ P ⊆ A from sdiff_subset)
  have mb := worth_mon v hv (show B \ P ⊆ B from sdiff_subset)
  rw [← eq]
  refine refill hv de dw ew (by linarith [fit.1]) (by linarith [fit.2.1])
    (by linarith [fit.1,fit.2.1]) ?_
  intro g gw
  linarith [fit.2.2 g (mem_sdiff.mp gw).1]
end E3130.Turn
open E3130.Turn

theorem epmms_no_reverse_hard {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a k b i : Fin n) (e : indexed a k b i)
    (A B X Y : Goods m) (h : four A B X Y) (yx : worth (u k) Y ≤ worth (u k) X) (s : fineSide (u k) A B X Y)
    (P Q R : Goods m) : ¬hardAt u k P Q R X := by
  intro d
  have l := d.low hu e
  obtain ⟨L,M,dj,eq,xl,xm⟩ := enough (hu k) h d.1 yx l s
  rw [union_comm Q R] at eq
  apply d.2.2.2.2.2
  rw [← eq]
  exact upperPair hu e k (d.1.ab.bc.ab.replace dj eq) (l.le.trans xl) (l.le.trans xm) xl xm
