import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy

/-!
# epmms_favorite_core

Topic: fair_division   Node: 617e127a6328

Provenance: helper lemma. OP-3130, IN-2742. Two-voter step in the split-choice route, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

In the four-index two-voter test suppose both voters are trapped, the reciprocal price bound holds from the first voter to the second, and the second insists outside Y. A triple outside Y approved in full by the first voter can be chosen with every part strictly dearer than X to that voter and hard for the second. For the second voter its favorite R costs less than Y after dropping X, and R contains an individual good of X dearer than the full difference between R and Y.
-/

set_option maxHeartbeats 3000000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.CorePrice
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4} {v : Fin m → ℝ}
    {A B C D E P Q R S T X Y : Goods m} {w : ℝ}

def balance (v : Fin m → ℝ) (X Y : Goods m) (w : ℝ) :=
  ∀ C D, four C D X Y → w ≤ max (worth v C) (worth v D)

lemma balanced (p : four A B X Y) (v : Fin m → ℝ)
    (xa : worth v X < worth v A) (xb : worth v X < worth v B) :
    ∃ C D, four C D X Y ∧ worth v X < worth v C ∧ worth v X < worth v D ∧
      balance v X Y (max (worth v C) (worth v D)) := by
  classical
  let Z := univ.filter fun z : Goods m × Goods m => four z.1 z.2 X Y
  let f := fun z : Goods m × Goods m => max (worth v z.1) (worth v z.2)
  have t : (A,B) ∈ Z := mem_filter.mpr ⟨mem_univ _,p⟩
  obtain ⟨⟨C,D⟩,g,mn⟩ := exists_min_image Z f ⟨_,t⟩
  have r : four C D X Y := (mem_filter.mp g).2
  have s : max (worth v C) (worth v D) ≤ max (worth v A) (worth v B) := mn _ t
  obtain ⟨l,k⟩ := max_le_iff.mp s
  refine ⟨C,D,r,?_,?_,fun U V z => mn (U,V) (mem_filter.mpr ⟨mem_univ _,z⟩)⟩
  · rcases le_max_iff.mp k with u|u <;> linarith only [fourSum r v,fourSum p v,xa,xb,u]
  · rcases le_max_iff.mp l with u|u <;> linarith only [fourSum r v,fourSum p v,xa,xb,u]

lemma residualBid (nn : ∀ k j, 0 ≤ u k j)
    (p : four A B X Y) (xa : worth (u a) X < worth (u a) A)
    (xb : worth (u a) X < worth (u a) B) (yx : worth (u a) Y ≤ worth (u a) X)
    (best : balance (u a) X Y (max (worth (u a) A) (worth (u a) B)))
    (r : four C D X Y) (small : worth (u a) C ≤ max (worth (u a) A) (worth (u a) B)) :
    takes u a D := by
  have dx : worth (u a) X ≤ worth (u a) D := by
    rcases le_max_iff.mp small with z|z <;>
      linarith only [fourSum p (u a), fourSum r (u a), xa,xb,z]
  apply bid (nn a) r.bc (yx.trans dx)
  · by_contra bad
    obtain ⟨L,s,l,h⟩ := break_ok bad
    have f := r.ab.replace disjoint_sdiff (union_sdiff_of_subset s)
    have ct := worth_diff (u a) s
    rw [worth_add _ r.ab.dj] at ct
    rcases le_max_iff.mp (best _ _ f) with k|k <;> linarith only [l,h,ct,small,k]
  exact epmms_ok_of_value _ _ _ dx r.ab.bc.dj

lemma grant (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : hardAt u b P Q R Y) (s : S ⊆ R)
    (l : worth (u b) S ≤ worth (u b) R - worth (u b) Y) :
    worth (u b) S < worth (u b) Y - worth (u b) Q := by
  have part : four (R \ S) (Q ∪ S) P Y := by
    intro j
    have k := d.1 j
    have w : j ∈ S → j ∈ R := @s j
    simp only [mem_union,mem_sdiff]
    grind
  have high : worth (u b) Y ≤ worth (u b) (R \ S) := by
    linarith only [l,worth_diff (u b) s]
  have pl := (d.low nn e).le
  by_contra! h
  have high' : worth (u b) Y ≤ worth (u b) (Q ∪ S) := by
    rw [worth_add _ (d.1.ab.bc.dj.mono_right s)]
    linarith
  have un : R ∪ Q = (R \ S) ∪ (Q ∪ S) := by
    rw [union_comm Q,← union_assoc,sdiff_union_of_subset s]
  apply d.2.2.2.2.2
  rw [un]
  exact upperPair nn e b part (pl.trans high) (pl.trans high') high high'

lemma light (nn : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : hardAt u b P Q R Y) (total : 4 * worth (u b) Y ≤ worth (u b) univ)
    (s : S ⊆ R) (l : ∀ j ∈ S, u b j ≤ worth (u b) R - worth (u b) Y) :
    worth (u b) S < worth (u b) Y - worth (u b) Q := by
  induction S using Finset.induction_on with
  | empty =>
    have z := d.flip.low nn e
    simpa [worth,additive_valuation] using sub_pos.mpr z
  | @insert j T hj ih =>
    have t : T ⊆ R := (Finset.insert_subset_iff.mp s).2
    have js : ({j} : Goods m) ⊆ R := singleton_subset_iff.mpr (s (mem_insert_self _ _))
    have pj : worth (u b) {j} ≤ worth (u b) R - worth (u b) Y := by
      simpa [worth,additive_valuation] using l j (mem_insert_self _ _)
    have jp := grant nn e d.flip js pj
    have tq := ih t (fun k hk => l k (mem_insert_of_mem hk))
    apply grant nn e d s
    rw [← singleton_union,worth_add _ (disjoint_singleton_left.mpr hj)]
    linarith only [fourSum d.1 (u b),total,jp,tq]
end E3130.CorePrice
open E3130.CorePrice

theorem epmms_favorite_core {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (pr : prices u a b X Y) (ins : insists u a b Y) :
    ∃ P Q R, hardAt u b P Q R Y ∧ takes u a P ∧ takes u a Q ∧ takes u a R ∧
      worth (u a) X < worth (u a) P ∧ worth (u a) X < worth (u a) Q ∧
      worth (u a) X < worth (u a) R ∧ worth (u b) (R \ X) < worth (u b) Y ∧
      ∃ j ∈ R ∩ X, worth (u b) R - worth (u b) Y < u b j := by
  obtain ⟨A,B,t⟩ := ta.2.1
  have r : drawn u a X Y B A := ⟨t.1.ab,t.2.2,t.2.1⟩
  have x1 := (ta.2.2.1 _ _ t).1
  have x2 := (ta.2.2.1 _ _ r).1
  obtain ⟨_,_,_,nx,_,yx,_⟩ := ta.1
  obtain ⟨_,_,_,_,ny,yx',_⟩ := tb.1
  have total : 4 * worth (u b) Y ≤ worth (u b) univ := by
    linarith only [fourSum t.1 (u b),yx',pr.1 _ _ t.1 t.2.1,pr.1 _ _ r.1 r.2.1]
  obtain ⟨C,D,k,xc,xd,mn⟩ := balanced t.1 (u a) x1 x2
  obtain ⟨P,Q,R,d,iv,_,p,q,z⟩ :=
    epmms_paired_strict_prices u hu a b c i e C D X Y k yx xc xd nx ny ins
  let E := (C ∪ D) \ (R \ X)
  have sc : R \ X ⊆ C ∪ D := by
    intro j hj
    have w := k j
    have g := d.1 j
    simp only [mem_union,mem_sdiff] at hj ⊢
    grind
  have f : four (R \ X) E X Y := k.replace disjoint_sdiff (union_sdiff_of_subset sc)
  have ae := residualBid hu k xc xd yx mn f ((worth_mon _ (hu a) sdiff_subset).trans iv.2.2.2)
  have low : worth (u b) (R \ X) < worth (u b) Y := by
    have high := pr.1 _ _ f.ab ae
    have pl := d.low hu e
    have ql := d.flip.low hu e
    have h := grant hu e d (show R ∩ X ⊆ R from inter_subset_left)
    have tot := worth_add (u b) (show Disjoint (R \ X) (R ∩ X) from
      sdiff_disjoint.mono_right inter_subset_right)
    rw [sdiff_union_inter] at tot
    by_contra! big
    have small := h (by linarith only [big,tot])
    linarith only [fourSum f (u b),fourSum d.1 (u b),tot,high,small,pl,yx']
  refine ⟨P,Q,R,d,p,q,z,iv.1.1,iv.2.1.1,iv.2.2.1,low,?_⟩
  by_contra! sm
  have tiny := light hu e d total inter_subset_left sm
  have tot := worth_add (u b) (show Disjoint (R \ X) (R ∩ X) from
    sdiff_disjoint.mono_right inter_subset_right)
  rw [sdiff_union_inter] at tot
  linarith only [fourSum d.1 (u b),d.low hu e,total,tot,tiny,low]
