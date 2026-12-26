import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnEssential
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoVoterCrossComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsCoverComparison
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider

/-!
# epmms_essential_mixed

Topic: fair_division   Node: 1bb0df82120e

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

At the ordered extremal obstruction for simultaneous failure of division outside X, suppose the first voter approves A, one portion of H. The second voter rejects the rest after deleting any one of its goods or replacing it with a strictly lower-ranked good in X or Y.
-/

set_option maxHeartbeats 2200000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
  {A B D E X Y Z : Goods m} {g j : Fin m}

lemma mixedDraw (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (p : four A B X Y) (ins : insists u a b Y) (aa : takes u a A) (bb : takes u b B)
    (bp : worth (u b) Y ≤ worth (u b) A) (ar : worth (u a) Y ≤ worth (u a) X)
    (br : worth (u b) Y ≤ worth (u b) X) : ∃ D E, drawn u a X Y D E := by
  by_cases ab : takes u a B
  · exact ⟨A,B,p,aa,ab⟩
  have ax : ¬ takes u a X := by
    intro t
    exact (ins A X B p.bc aa t bb).low hu e |>.not_ge bp
  rcases le_total (worth (u a) B) (worth (u a) X) with k|k
  · have xa := (higher hu e a p.ab ax ar k).1.le
    obtain ⟨D,E,d,w,ad,ae⟩ := upperPair hu e a p.bc (k.trans xa) k (ar.trans xa) ar
    have f := p.bc.replace d w
    have h := ins D E B f ad ae bb
    have eq := congrArg (worth (u b)) w
    rw [worth_add _ d,worth_add _ p.bc.dj] at eq
    exfalso
    linarith only [eq,bp,br,h.low hu e,h.flip.low hu e]
  have ba := (higher hu e a p.bc.ab ab (ar.trans k) k).1.le
  obtain ⟨D,E,d,w,t,r⟩ := upperPair hu e a p (k.trans ba) k ((ar.trans k).trans ba) (ar.trans k)
  exact ⟨_,_,p.replace d w,t,r⟩

lemma exchangeDraw (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (p : four A B X Y) (ins : insists u a b Y) (aa : takes u a A)
    (bb : takes u b (Relabel (Equiv.swap g j) B)) (gb : g ∈ B) (jx : j ∈ X)
    (bp : worth (u b) Y ≤ worth (u b) A)
    (ar : worth (u a) Y ≤ worth (u a) (Relabel (Equiv.swap g j) X))
    (br : worth (u b) Y ≤ worth (u b) (Relabel (Equiv.swap g j) X)) :
    ∃ D E, drawn u a (Relabel (Equiv.swap g j) X) Y D E := by
  have jy := disjoint_left.mp p.bc.ab.cd.bc.dj jx
  have gy := disjoint_left.mp p.ab.cd.bc.dj gb
  have q := fourSwap (g:=g) (h:=j) (by simp [gy,jy]) p
  rw [sameSet (g:=g) (h:=j) (A:=A) (by
    simp [disjoint_right.mp p.dj gb,disjoint_right.mp p.bc.dj jx])] at q
  exact mixedDraw hu e q ins aa bb bp ar br

lemma flipDraw (f : ∃ D E, drawn u a X Y D E) :
    ∃ D E, drawn u a Y X D E := by
  obtain ⟨D,E,p,d,h⟩ := f
  exact ⟨_,_,p.cd,d,h⟩
end E3130.Joint

theorem epmms_essential_mixed {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (r : Test u a b X Y) (ma : missing (u a) X) (mb : missing (u b) X)
    (orda : togetherOrder u a b X Y) (sa : essential u a b X Y) (sb : essential u b a X Y)
    (A B : Goods m) (p : four A B X Y) (aa : takes u a A) (g : Fin m) (gb : g ∈ B) :
    (¬ takes u b (B.erase g)) ∧
    ∀ j ∈ X ∪ Y, u a j < u a g ∨ u b j < u b g →
      ¬ takes u b (Relabel (Equiv.swap g j) B) := by
  have gx := disjoint_left.mp p.ab.bc.dj gb
  have gy := disjoint_left.mp p.ab.cd.bc.dj gb
  have ng : g ∉ X ∪ Y := by simp [gx,gy]
  have hiA := sa g ng
  have hiB := sb g ng
  have bp := (r.high hu e p aa).le
  constructor
  · intro t
    have f : four A (B.erase g) (insert g Y) X := by
      intro l
      have h := p l
      by_cases lg : l = g
      · subst l
        simp [disjoint_right.mp p.dj gb,gx]
      simp [lg]
      omega
    have lift (k : Fin 4) : worth (u k) (insert g Y) = worth (u k) Y + u k g := by
      simp [worth,additive_valuation,gy,add_comm]
    apply hiA.2.1
    apply flipDraw
    exact mixedDraw hu e f r.mx.1 aa t bp (by rw [lift]; exact hiA.1.le)
      (by rw [lift]; exact hiB.1.le)
  intro j jm cheap t
  rcases mem_union.mp jm with jx|jy
  · have yx := (ma.less r hu e).le
    have byx := (mb.less r.swap hu (swapIndex e)).le
    have k : u a j ≤ u a g ∧ u b j ≤ u b g := by
      rcases orda g ng j jm with ⟨k,l⟩|k
      · exact False.elim (cheap.elim (not_lt_of_ge k) (not_lt_of_ge l))
      exact k
    apply hiA.2.2.2 j jx cheap
    apply flipDraw
    exact exchangeDraw hu e p r.my.1 aa t gb jx (byx.trans bp)
      (by rw [swapCost _ gx jx]; exact le_add_of_le_of_nonneg yx (sub_nonneg.mpr k.1))
      (by rw [swapCost _ gx jx]; exact le_add_of_le_of_nonneg byx (sub_nonneg.mpr k.2))
  have a1 := hiA.2.2.1 j jy cheap
  have b1 := hiB.2.2.1 j jy cheap.symm
  apply a1.2
  apply flipDraw
  exact exchangeDraw hu e p.cd r.mx.1 aa t gb jy bp
    (by rw [swapCost _ gy jy]; exact a1.1.le)
    (by rw [swapCost _ gy jy]; exact b1.1.le)
