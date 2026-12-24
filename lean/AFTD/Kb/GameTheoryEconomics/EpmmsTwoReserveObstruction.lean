import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedReserveObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairSeparated
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite

/-!
# epmms_two_reserve_obstruction

Topic: fair_division   Node: ae900cbe8521

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

Suppose the four indices are distinct, prices are nonnegative and sorted within X, Y and the complement, both a and b are trapped, reciprocal prices hold and b insists against a outside X. Consider a reserve T in Y with a most valuable member g for b, the rest of T worth at least each remaining Y item to b. Then it is impossible that on every division of the complement of X and Y into three parts each below Y in a prices, a can distribute the goods of Y outside T among these parts so as to approve all three bundles. The two most valuable goods of Y to b suffice as a reserve.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

lemma Test.strip (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (r : worth (u b) X ≤ worth (u b) R) (W : Goods m) (sw : W ⊆ R)
    (sm : ∀ j ∈ W, u b j ≤ worth (u b) T) :
    worth (u b) X < worth (u b) (R \ W) := by
  have p := (t.fixed f r).low t.nn t.idx
  have h := (t.fixed f.ab r).flip
  have add (S : Goods m) (s : S ⊆ R) : four (P ∪ T) (Q ∪ S) (R \ S) X := by
    intro j
    have hj := (t.fixed f r).1 j
    have sj : j ∈ S → j ∈ R := @s j
    simp only [mem_sdiff,mem_union] at hj ⊢
    grind
  induction W using Finset.induction_on with
  | empty =>
    rw [sdiff_empty]
    by_contra! z
    exact t.reject (fourTop t.nn t.idx b (t.fixed f r).1.cd.bc.ab p.le
      ((t.fixed f r).flip.low t.nn t.idx).le z)
  | @insert j S js ih =>
    obtain ⟨jr,s⟩ := insert_subset_iff.mp sw
    have hi := ih s (fun k hk => sm k (mem_insert_of_mem hk))
    have cap := t.noCut h (D:=R \ S) (sdiff_subset.trans subset_union_right) hi.le
    have q : worth (u b) (Q ∪ insert j S) ≤ worth (u b) X := by
      rw [worth_add _ (f.part.ab.bc.dj.mono_right sw),show worth (u b) (insert j S) =
        u b j + worth (u b) S from sum_insert js]
      rw [worth_add _ f.ab.separate] at cap
      linarith only [cap,worth_diff (u b) s,sm j (mem_insert_self j S)]
    by_contra! z
    exact t.reject (fourTop t.nn t.idx b (add _ sw).cd.bc.ab p.le q z)

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

structure Guard (v : Fin m → ℝ) (Y T : Goods m) (g : Fin m) : Prop where
  sub : T ⊆ Y
  mem : g ∈ T
  top : ∀ j ∈ T, v j ≤ v g
  fine : ∀ j ∈ Y \ T, v j ≤ worth v (T \ {g})

lemma Test.belowGuard (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Guard (u b) Y T g) (h : worth (u b) (R \ Y) ≤ worth (u b) X) :
    worth (u b) R < worth (u b) X := by
  by_contra! hi
  refine (t.strip f hi (R ∩ Y) inter_subset_left ?_).not_ge ?_
  · intro j w
    exact (top.fine j (mem_sdiff.mpr ⟨(mem_inter.mp w).2,
      disjoint_left.mp f.ac.separate (mem_inter.mp w).1⟩)).trans
        (worth_mon _ (t.nn b) sdiff_subset)
  apply le_trans _ h
  apply worth_mon _ (t.nn b)
  intro j k
  simp only [mem_inter,mem_sdiff] at k ⊢
  tauto

lemma Test.pivotGuard (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Guard (u b) Y T g) (p : worth (u b) (P \ Y) ≤ worth (u b) X)
    (q : worth (u b) (Q \ Y) ≤ worth (u b) X)
    (r : worth (u b) (R \ Y) ≤ worth (u b) X) :
    worth (u b) X < worth (u b) (P \ Y) + u b g := by
  have lt := t.single f (t.belowGuard f.ac top p) (t.belowGuard f.ab.ac top q) (t.belowGuard f top r) top.top
  have sub := singleton_subset_iff.mpr top.mem
  have hi : worth (u b) X ≤ worth (u b) (P ∪ {g}) := by
    rwa [worth_add _ (f.separate.mono_right sub),SortedBins.priceOne]
  by_contra! bad
  refine (t.strip (f.add t.nn sub).ac hi (P ∩ Y) (inter_subset_left.trans subset_union_left) ?_).not_ge ?_
  · intro j w
    exact top.fine j (mem_sdiff.mpr ⟨(mem_inter.mp w).2,
      disjoint_left.mp f.separate (mem_inter.mp w).1⟩)
  have dd : Disjoint (P \ Y) ({g} : Goods m) :=
    f.separate.mono sdiff_subset sub
  rw [← SortedBins.priceOne (u b) g,←worth_add _ dd] at bad
  apply le_trans _ bad
  apply worth_mon _ (t.nn b)
  intro j k
  simp only [mem_inter,mem_union,mem_sdiff] at k ⊢
  tauto

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

lemma Test.lessGuard (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Guard (u b) Y T g) (must : worth (u b) X < worth (u b) Y + u b g)
    (p : four D E F (X ∪ Y)) (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (reject : ¬ takes u b D) (d : P \ Y = D) : worth (u b) D < worth (u b) X := by
  by_contra! hi
  have dp : D ⊆ P := d ▸ sdiff_subset
  have big := hi.trans (worth_mon _ (t.nn b) dp)
  have j := t.noCut (t.fixed f.ac big).flip (dp.trans subset_union_right) hi
  have k := t.noCut (t.fixed f.ac.ab big).flip (dp.trans subset_union_right) hi
  rw [worth_add _ f.ac.separate] at j
  rw [worth_add _ f.ab.separate] at k
  have total := fourSum f.part (u b)
  rw [worth_add _ f.dj] at total
  have p' := joinPair p dj
  have original := fourSum p' (u b)
  have one : u b g ≤ worth (u b) T := by
    rw [← SortedBins.priceOne (u b) g]
    exact worth_mon _ (t.nn b) (singleton_subset_iff.mpr top.mem)
  have cheap : worth (u b) (E ∪ F) ≤ worth (u b) D := by
    linarith only [one,j,k,total,original,big,hi,must]
  exact reject (fourTop t.nn t.idx b p' cheap hi (yx.trans hi))

lemma Test.allBelowGuard (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Guard (u b) Y T g) (must : worth (u b) X < worth (u b) Y + u b g)
    (p : four D E F (X ∪ Y)) (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (ay : worth (u a) Y ≤ worth (u a) X) (price : prices u b a X Y)
    (da : worth (u a) D < worth (u a) Y) (d : P \ Y = D) :
    worth (u b) D < worth (u b) X :=
  t.lessGuard f top must p dj yx (fun hd =>
    ((da.trans_le ay).not_ge (price.1 _ _ (joinPair p dj) hd).le)) d

lemma Test.coreGuard (t : Test u a b c i X) (top : Guard (u b) Y T g)
    (must : worth (u b) X < worth (u b) Y + u b g)
    (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (ay : worth (u a) Y ≤ worth (u a) X) (price : prices u b a X Y)
    (freeA : free u a X Y T)
    (p : four D E F (X ∪ Y))
    (da : worth (u a) D < worth (u a) Y) (ea : worth (u a) E < worth (u a) Y)
    (fa : worth (u a) F < worth (u a) Y) :
    worth (u b) X < worth (u b) D + u b g := by
  obtain ⟨P,Q,R,f,d,q,r⟩ := freeA D E F p da ea fa
  have h := t.allBelowGuard f top must p dj yx ay price da d
  have i := t.allBelowGuard f.ab top must p.ab dj yx ay price ea q
  have j := t.allBelowGuard f.ac top must p.ab.bc.ab dj yx ay price fa r
  subst D E F
  exact t.pivotGuard f top h.le i.le j.le


lemma Test.halvesGuard (t : Test u a b c i X) (top : Guard (u b) Y T g)
    (must : worth (u b) X < worth (u b) Y + u b g)
    (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (ay : worth (u a) Y ≤ worth (u a) X) (price : prices u b a X Y)
    (freeA : free u a X Y T)
    (parts : four A B X Y) (bh : worth (u b) X < worth (u b) B)
    (sd : D ⊆ A) (da : appears (u a) X Y D)
    (ea : appears (u a) X Y (A \ D)) : False := by
  obtain ⟨E,F,p,ld,le,lf⟩ := da
  obtain ⟨I,J,v,li,lj,lk⟩ := ea
  obtain ⟨P,Q,R,f,d,q,r⟩ := freeA D E F p ld le lf
  have cr := t.coreGuard top must dj yx ay price freeA p.bc.ab lf ld le
  have ca := t.coreGuard top must dj yx ay price freeA v li lj lk
  have hi : worth (u b) X ≤ worth (u b) (R ∪ T) := by
    rw [worth_add _ f.ac.separate]
    apply cr.le.trans
    refine add_le_add (worth_mon _ (t.nn b) ?_) ?_
    · rw [← r]
      exact sdiff_subset
    rw [← SortedBins.priceOne (u b) g]
    exact worth_mon _ (t.nn b) (singleton_subset_iff.mpr top.mem)
  have hard := t.force f hi
  have gy : g ∈ Y := top.sub top.mem
  have gp : g ∉ P := disjoint_left.mp f.separate.symm top.mem
  have sub : B ∪ ((A \ D) ∪ {g}) ⊆ Q ∪ (R ∪ T) := by
    intro j hj
    have eq := f.part j
    have all := parts j
    have z := Finset.ext_iff.mp d j
    have h : j ∈ D → j ∈ A := @sd j
    simp only [mem_union,mem_sdiff,mem_singleton] at hj eq z ⊢
    grind
  have upper := t.noCut hard (subset_union_left.trans sub) bh.le
  have eq := worth_add (u b) f.close.ab.bc.dj
  have mono := worth_mon _ (t.nn b) sub
  have ag : Disjoint A ({g} : Goods m) :=
    parts.cd.bc.dj.mono_right (singleton_subset_iff.mpr gy)
  have bg : Disjoint B ({g} : Goods m) :=
    parts.ab.cd.bc.dj.mono_right (singleton_subset_iff.mpr gy)
  rw [worth_add _ (disjoint_union_right.mpr ⟨parts.dj.symm.mono_right
        (show A \ D ⊆ A from sdiff_subset),bg⟩),
    worth_add _ (ag.mono_left sdiff_subset),SortedBins.priceOne] at mono
  linarith only [upper,mono,eq,ca]

lemma Test.mustGuard (t : Test u a b c i X) (top : Guard (u b) Y T g)
    (freeA : free u a X Y T) (p : four D E F (X ∪ Y))
    (aa : worth (u a) D < worth (u a) Y ∧ worth (u a) E < worth (u a) Y ∧
      worth (u a) F < worth (u a) Y)
    (bb : worth (u b) D < worth (u b) Y ∧ worth (u b) E < worth (u b) Y ∧
      worth (u b) F < worth (u b) Y) (yx : worth (u b) Y ≤ worth (u b) X) :
    worth (u b) X < worth (u b) Y + u b g := by
  obtain ⟨P,Q,R,f,rfl,rfl,rfl⟩ := freeA D E F p aa.1 aa.2.1 aa.2.2
  have high := t.pivotGuard f top (bb.1.le.trans yx) (bb.2.1.le.trans yx) (bb.2.2.le.trans yx)
  exact high.trans (add_lt_add_left bb.1 _)

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins

theorem epmms_two_reserve_obstruction {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (T : Goods m) (g : Fin m) (top : Guard (u b) Y T g) :
    ¬ free u a X Y T := by
  intro fa
  obtain ⟨D,E,F,p,aa,bb,dj,ay,yx,nx⟩ := together hu e o ta tb ab
  have t : Test u a b c i X := ⟨hu,e,h,nx⟩
  have must := t.mustGuard top fa p aa bb yx
  obtain ⟨A,B,r⟩ := ta.2.1
  have r' : drawn u a X Y B A := ⟨r.1.ab,r.2.2,r.2.1⟩
  obtain ⟨s,_⟩ := screenOf hu (swapIndex e) r.1 o (ta.2.2.1 _ _ r).1 (ta.2.2.1 _ _ r').1 ta
  rcases splitBoth s r.1 with ⟨C,z,k,l⟩|⟨C,z,k,l⟩
  · exact t.halvesGuard top must dj yx ay ba fa r.1 (ab.1 _ _ r'.1 r'.2.1) z k l
  exact t.halvesGuard top must dj yx ay ba fa r'.1 (ab.1 _ _ r.1 r.2.1) z k l
