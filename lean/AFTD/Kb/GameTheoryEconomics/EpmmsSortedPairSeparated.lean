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
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.Tcs.M

/-!
# epmms_sorted_pair_separated

Topic: fair_division   Node: 9b6ba0d8f66d

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

The sorted pair cannot occur if for each voter separately the difference between any distinct bundle prices is at least the price of every item in Y, with a positive step for each voter. This includes integer valuations with each item in Y worth zero or one to each of the two voters. Only the traps, one direction of prices, and the same direction of paired demand at X are needed.
-/

set_option maxHeartbeats 3200000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.SortedBins
variable {m : ℕ} {v w : Fin m → ℝ}
  {A B H P Q R D E F U V S T L X Y : Goods m} {g c d z : Fin m} {x y : ℝ}
def separated (v : Fin m → ℝ) (δ : ℝ) :=
  ∀ J K : Goods m, worth v J < worth v K → worth v J + δ ≤ worth v K
variable {δ : ℝ}

def evenLoad (v : Fin m → ℝ) (X D E F : Goods m) (δ : ℝ) :=
  ∀ S ∈ [D,E,F], worth v X < worth v S →
    ∀ T ∈ [D,E,F], worth v S ≤ worth v T + δ

lemma raiseFirst (nn : ∀ j, 0 ≤ v j) (sm : v g ≤ δ) (out : g ∉ D)
    (de : worth v D ≤ worth v E) (df : worth v D ≤ worth v F)
    (z : evenLoad v X D E F δ) : evenLoad v X (insert g D) E F δ := by
  have val : worth v (insert g D) = v g + worth v D := sum_insert out
  have lift {S : Goods m} (l : S ∈ [D,E,F]) (p : worth v X < worth v S) :
      ∀ T ∈ [insert g D,E,F], worth v S ≤ worth v T + δ := by
    have u := z S l p D (by simp)
    have w := z S l p E (by simp)
    have q := z S l p F (by simp)
    intro T t
    simp at t
    rcases t with rfl|rfl|rfl <;> linarith [nn g]
  intro S s p
  simp at s
  rcases s with rfl|rfl|rfl
  · intro T t
    simp at t
    rcases t with rfl|rfl|rfl <;> linarith [nn g]
  · exact lift (by simp) p
  exact lift (by simp) p

lemma evenLoad.ab (z : evenLoad v X D E F δ) : evenLoad v X E D F δ := by
  have hh (P : Goods m) : P ∈ [E,D,F] → P ∈ [D,E,F] := by simp;tauto
  exact fun S m p T t => z _ (hh S m) p _ (hh T t)
lemma evenLoad.bc (z : evenLoad v X D E F δ) : evenLoad v X D F E δ := by
  have hh (P : Goods m) : P ∈ [D,F,E] → P ∈ [D,E,F] := by simp;tauto
  exact fun S m p T t => z _ (hh S m) p _ (hh T t)

lemma balance (nn : ∀ j, 0 ≤ v j) (small : ∀ j ∈ Y, v j ≤ δ)
    (p : four D E F (X ∪ Y)) (dy : Disjoint X Y)
    (dx : worth v D ≤ worth v X) (ex : worth v E ≤ worth v X)
    (fx : worth v F ≤ worth v X) :
    ∃ P Q R, four P Q R X ∧ evenLoad v X P Q R δ ∧ P \ Y ⊆ D ∧ Q \ Y ⊆ E ∧ R \ Y ⊆ F := by
  have go : ∀ S ⊆ Y, ∃ P Q R, four P Q R (X ∪ (Y \ S)) ∧ evenLoad v X P Q R δ ∧
      P \ Y ⊆ D ∧ Q \ Y ⊆ E ∧ R \ Y ⊆ F := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨D,E,F,by simpa using p,?_,sdiff_subset,sdiff_subset,sdiff_subset⟩
      intro L l q
      simp at l
      rcases l with rfl|rfl|rfl <;> linarith
    | @insert j S js ih =>
      intro incl
      obtain ⟨jy,sy⟩ := insert_subset_iff.mp incl
      obtain ⟨L,M,N,b,r,dl,em,fn⟩ := ih sy
      have step {K U V : Goods m} (f : four K U V (X ∪ (Y \ S))) :
          four (insert j K) U V (X ∪ (Y \ insert j S)) ∧ j ∉ K ∧
            insert j K \ Y ⊆ K \ Y := by
        have xj := disjoint_left.mp dy.symm jy
        have d := f j
        simp only [mem_union,mem_sdiff] at d
        refine ⟨?_,by grind,?_⟩
        · intro i
          have t := f i
          simp only [mem_union,mem_insert,mem_sdiff] at t ⊢
          grind
        intro i k
        simp only [mem_sdiff,mem_insert] at k ⊢
        grind
      rcases le_total (worth v L) (worth v M) with lm|ml
      · rcases le_total (worth v L) (worth v N) with ln|nl
        · obtain ⟨u,z,h⟩ := step b
          exact ⟨_,_,_,u,raiseFirst nn (small j jy) z lm ln r,h.trans dl,em,fn⟩
        obtain ⟨u,z,h⟩ := step b.bc.ab
        exact ⟨_,_,_,u.ab.bc,(raiseFirst nn (small j jy) z nl (nl.trans lm) r.bc.ab).ab.bc,dl,em,h.trans fn⟩
      rcases le_total (worth v M) (worth v N) with mn|nm
      · obtain ⟨u,z,h⟩ := step b.ab
        exact ⟨_,_,_,u.ab,(raiseFirst nn (small j jy) z ml mn r.ab).ab,dl,h.trans em,fn⟩
      obtain ⟨u,z,h⟩ := step b.bc.ab
      exact ⟨_,_,_,u.ab.bc,(raiseFirst nn (small j jy) z (nm.trans ml) nm r.bc.ab).ab.bc,dl,em,h.trans fn⟩
  simpa using go Y Subset.rfl

variable {u : Fin 4 → Fin m → ℝ} {a : Fin 4}
lemma quotaOk (l : separated v δ) (dj : Disjoint D E)
    (price : worth v E ≤ worth v D + δ) : ok v D E := by
  by_contra bad
  obtain ⟨W,s,a,b⟩ := break_ok bad
  have z := worth_diff v s
  rw [worth_add v dj] at z
  linarith [l _ _ a]

lemma rejectedAll (nn : ∀ k g, 0 ≤ u k g)
    (l : separated (u a) δ) (d : 0 < δ) (nx : ¬takes u a X)
    (p : four P Q R X) (z : evenLoad (u a) X P Q R δ) :
    ∀ D ∈ [P,Q,R], worth (u a) X < worth (u a) D := by
  intro D hm
  by_contra low
  have all {S : Goods _} (h : S ∈ [P,Q,R]) (sj : Disjoint X S) : ok (u a) X S := by
    apply quotaOk l sj
    by_cases hi : worth (u a) X < worth (u a) S
    · linarith [z _ h hi _ hm]
    linarith
  have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
  apply nx
  have w := p.cd.bc.ab
  refine ⟨_,e.tabPart w,0,by simp [tab],?_⟩
  intro j
  fin_cases j
  · simpa [tab] using own _ (nn a) X
  · simpa [tab] using all (by simp) w.dj
  · simpa [tab] using all (by simp) w.bc.dj
  simpa [tab] using all (by simp) w.cd.bc.dj

lemma loadAccept (nn : ∀ k g, 0 ≤ u k g)
    (l : separated (u a) δ) (d : 0 < δ) (p : four P Q R X)
    (z : evenLoad (u a) X P Q R δ) (px : worth (u a) X < worth (u a) P) : takes u a P := by
  have h (S : Goods m) (m1 : S ∈ [P,Q,R]) : worth (u a) S ≤ worth (u a) P + δ := by
    rcases lt_or_ge (worth (u a) X) (worth (u a) S) with p1|p1
    · exact z S m1 p1 P (by simp)
    linarith
  exact E3130.Sieve.bid (nn a) p.ab.bc px.le
    (quotaOk l p.dj (h Q (by simp))) (quotaOk l p.bc.dj (h R (by simp)))

lemma separatedRoom (nn : ∀ k g, 0 ≤ u k g) (l : separated (u a) δ) (d : 0 < δ)
    (n : ¬takes u a X) (p : four D E F (X ∪ Y)) (j : Disjoint X Y)
    (small : ∀ g ∈ Y, u a g ≤ δ)
    (dy : worth (u a) D < worth (u a) Y) (ey : worth (u a) E < worth (u a) Y)
    (fy : worth (u a) F < worth (u a) Y) (yx : worth (u a) Y ≤ worth (u a) X) :
    3 * δ ≤ E3130.Sieve.excess (u a) X := by
  obtain ⟨P,Q,R,w,z,_⟩ := balance (nn a) small p j (dy.le.trans yx)
    (ey.le.trans yx) (fy.le.trans yx)
  have t := rejectedAll nn l d n w z
  unfold E3130.Sieve.excess
  linarith [E3130.Sieve.fourSum w (u a),l X P (t _ (by simp)),
    l X Q (t _ (by simp)),l X R (t _ (by simp))]
end E3130.SortedBins
open E3130.SortedBins E3130.Ordering

theorem epmms_sorted_pair_separated {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (price : E3130.Obstacle.prices u a b X Y) (ins : insists u a b X)
    (δ ε : ℝ) (d : 0 < δ) (r : 0 < ε) (small : ∀ j ∈ Y, u a j ≤ δ)
    (fine : ∀ j ∈ Y, u b j ≤ ε)
    (la : E3130.SortedBins.separated (u a) δ) (lb : E3130.SortedBins.separated (u b) ε) :
    False := by
  obtain ⟨D,E,F,p,⟨da,ea,fa⟩,⟨db,eb,fb⟩,dj,yx,zy,nx⟩ :=
    E3130.SortedBins.together hu e o ta tb price
  have room := separatedRoom hu lb r nx p dj fine db eb fb zy
  obtain ⟨_,_,_,ax,_⟩ := ta.1
  obtain ⟨P,Q,R,h,z,dp,eq,fr⟩ := balance (hu a) small p dj
    (da.le.trans yx) (ea.le.trans yx) (fa.le.trans yx)
  have t := rejectedAll hu la d ax h z
  have ap := loadAccept hu la d h z (t P (by simp))
  have aq := loadAccept hu la d h.ab z.ab (t Q (by simp))
  have ar := loadAccept hu la d h.bc.ab z.bc.ab (t R (by simp))
  have sm : ∀ j ∈ Y, u b j ≤ E3130.Sieve.excess (u b) X :=
    fun j m => by linarith [fine j m]
  rcases epmms_mixed_favorite u hu a b c i e P Q R X Y h ins nx ap aq ar sm with b1|b2|b3
  · linarith [worth_mon _ (hu b) dp]
  · linarith [worth_mon _ (hu b) eq]
  linarith [worth_mon _ (hu b) fr]
