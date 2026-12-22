import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitMixedPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction

/-!
# epmms_sorted_common_bins

Topic: fair_division   Node: 167023bd7527

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

In a sorted two-voter obstruction on X and Y, the goods outside both X and Y admit a common partition into three bundles each worth strictly less than Y to both voters. Only one direction of reciprocal prices is needed in addition to the traps and ordering.
-/

set_option maxHeartbeats 3200000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.SortedBins
variable {m : ℕ} {v w : Fin m → ℝ}
  {A B H P Q R D E F U V S T L X Y : Goods m} {g c d z : Fin m} {x y : ℝ}
open E3130.Ordering
variable {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}

lemma gapOf (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (h : four A B X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (d : hardAt u b P Q R Y) : lowGap (u b) (worth (u b) Y) (A ∪ B) P := by
  refine ⟨d.low hu e,?_⟩
  intro D sub dp
  by_contra! z
  let E := (A ∪ B) \ D
  have q : four D E X Y := h.replace disjoint_sdiff (union_sdiff_of_subset sub)
  have cost : worth (u b) E = worth (u b) (A ∪ B) - worth (u b) D := priceRest _ sub
  exact (crosses d hu e q z.1 (by linarith [z.2]) yx).1 dp.symm

lemma screenOf (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (h : four A B X Y) (o : sortedIn u X Y)
    (xa : worth (u b) X < worth (u b) A) (xb : worth (u b) X < worth (u b) B)
    (t : trapped u b X Y) :
    screen (u b) (worth (u b) Y) (A ∪ B) A B ∧ worth (u b) Y ≤ worth (u b) X ∧ ¬takes u b X := by
  obtain ⟨_,_,_,nx,_,yx,_,_,⟨P,Q,R,d⟩,_⟩ := t.1
  refine ⟨⟨hu b,?_,yx.trans_lt xa,yx.trans_lt xb,
    ⟨P,Q,d.1.dj,gapOf hu e h yx d,gapOf hu e h yx d.flip⟩⟩,yx,nx⟩
  have no (g) (hg : g ∈ A ∪ B) : g ∉ X ∧ g ∉ Y := by
    have i := h g
    simp only [mem_union] at hg
    grind
  intro g j k l q
  rcases q.eq_or_lt with rfl|p
  · exact le_rfl
  exact o g k p (by unfold grouped; simp [no g j,no k l]) b

lemma together (hu : ∀ k g, 0 ≤ u k g) (e : indexed a b c i)
    (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (price : E3130.Obstacle.prices u a b X Y) :
    ∃ D E F, four D E F (X ∪ Y) ∧
      (worth (u a) D < worth (u a) Y ∧ worth (u a) E < worth (u a) Y ∧
       worth (u a) F < worth (u a) Y) ∧
      (worth (u b) D < worth (u b) Y ∧ worth (u b) E < worth (u b) Y ∧
       worth (u b) F < worth (u b) Y) ∧
      Disjoint X Y ∧ worth (u a) Y ≤ worth (u a) X ∧ worth (u b) Y ≤ worth (u b) X ∧
      ¬ takes u b X := by
  obtain ⟨A,B,d⟩ := ta.2.1
  have r : drawn u a X Y B A := ⟨d.1.ab,d.2.2,d.2.1⟩
  obtain ⟨f,yx,_⟩ := screenOf hu (swapIndex e) d.1 o (ta.2.2.1 _ _ d).1 (ta.2.2.1 _ _ r).1 ta
  obtain ⟨g,zy,nx⟩ := screenOf hu e d.1 o (price.1 _ _ d.1 d.2.1) (price.1 _ _ r.1 d.2.2) tb
  obtain ⟨D,E,F,k,de,df,ef,da,ea,fa,db,eb,fb⟩ :=
    epmms_two_low_packing _ _ _ _ A B (A ∪ B) d.1.dj rfl f g
  have xy := d.1.bc.ab.cd.bc.dj
  refine ⟨D,E,F,?_,⟨da,ea,fa⟩,⟨db,eb,fb⟩,xy,yx,zy,nx⟩
  intro j
  have p := d.1 j
  have g := Finset.ext_iff.mp k j
  have q : j ∈ D → j ∉ E := fun a => disjoint_left.mp de a
  have t : j ∈ D → j ∉ F := fun a => disjoint_left.mp df a
  have w : j ∈ E → j ∉ F := fun a => disjoint_left.mp ef a
  simp only [mem_union] at g ⊢
  grind
end E3130.SortedBins
open E3130.SortedBins E3130.Ordering

theorem epmms_sorted_common_bins {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (price : E3130.Obstacle.prices u a b X Y) :
    ∃ D E F, four D E F (X ∪ Y) ∧
      (worth (u a) D < worth (u a) Y ∧ worth (u a) E < worth (u a) Y ∧
       worth (u a) F < worth (u a) Y) ∧
      (worth (u b) D < worth (u b) Y ∧ worth (u b) E < worth (u b) Y ∧
       worth (u b) F < worth (u b) Y) := by
  obtain ⟨_,_,_,p,j,k,_⟩ := E3130.SortedBins.together hu e o ta tb price
  exact ⟨_,_,_,p,j,k⟩
