import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsLowResidualGap
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedCommonBins
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairObstruction
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedPairSeparated
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoLowPacking
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSortedObstruction

/-!
# epmms_sorted_reserve_obstruction

Topic: fair_division   Node: 761d6e95bc3e

Provenance: helper lemma. OP-3130, IN-2561. Two-voter test for the split-choice route. See state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515, Section 6.

For four indexed voters with nonnegative additive prices suppose the regions X,Y and their complement are sorted, both voters a and b are trapped, reciprocal prices hold and b insists against a outside X. Let T be a subset of Y with a b-most expensive member g of T such that the b-price of T minus g is at least three times each b-price in Y outside T. It is impossible that for every ordered partition D,E,F of the complement of X and Y priced strictly below Y in each part by a, a can approve three parts P,Q,R partitioning the complement of X and T with P minus Y equal to D, Q minus Y equal to E and R minus Y equal to F.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve
namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

structure Test (u : Fin 4 → Fin m → ℝ) (a b c i : Fin 4) (X : Goods m) : Prop where
  nn : ∀ k j, 0 ≤ u k j
  idx : indexed a b c i
  demand : insists u a b X
  reject : ¬ takes u b X

structure Loose (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (P Q R X T : Goods m) : Prop where
  part : four P Q R (X ∪ T)
  dj : Disjoint X T
  first : takes u a P
  second : takes u a Q
  third : takes u a R

lemma Loose.ab (f : Loose u a P Q R X T) : Loose u a Q P R X T :=
  ⟨f.part.ab,f.dj,f.second,f.first,f.third⟩
lemma Loose.bc (f : Loose u a P Q R X T) : Loose u a P R Q X T :=
  ⟨f.part.bc,f.dj,f.first,f.third,f.second⟩
lemma Loose.ac (f : Loose u a P Q R X T) : Loose u a R Q P X T := f.ab.bc.ab
lemma Loose.separate (f : Loose u a P Q R X T) : Disjoint P T :=
  (disjoint_union_right.mp f.part.cd.bc.dj).2

lemma Loose.add (f : Loose u a P Q R X T) (nn : ∀ k j, 0 ≤ u k j) (sub : S ⊆ T) :
    Loose u a (P ∪ S) Q R X (T \ S) := by
  refine ⟨?_,f.dj.mono_right sdiff_subset,
    epmms_takes_of_subset _ nn a _ _ subset_union_left f.first,f.second,f.third⟩
  intro j
  have p := f.part j
  have d : j ∈ X → j ∉ T := fun h => disjoint_left.mp f.dj h
  have s : j ∈ S → j ∈ T := @sub j
  simp only [mem_union,mem_sdiff] at p ⊢
  grind

lemma Loose.close (f : Loose u a P Q R X T) : four P Q (R ∪ T) X := by
  intro j
  have p := f.part j
  have d : j ∈ X → j ∉ T := fun h => disjoint_left.mp f.dj h
  simp only [mem_union] at p ⊢
  grind

lemma Test.force (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (h : worth (u b) X ≤ worth (u b) (R ∪ T)) : hardAt u b P Q (R ∪ T) X := by
  have pay := epmms_takes_of_subset u t.nn a R (R ∪ T) subset_union_left f.third
  rcases commonForce t.nn t.idx t.demand t.reject f.close f.first f.second pay with z|z|z
  · exact z
  · exact False.elim ((z.low t.nn t.idx).not_ge h)
  exact False.elim ((z.flip.low t.nn t.idx).not_ge h)

lemma Test.above (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (p : worth (u b) P < worth (u b) X) (q : worth (u b) Q < worth (u b) X) :
    worth (u b) X < worth (u b) (R ∪ T) := by
  by_contra! h
  exact t.reject (fourTop t.nn t.idx b f.close.cd.bc.ab p.le q.le h)

lemma Test.fixed (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (h : worth (u b) X ≤ worth (u b) R) : hardAt u b (P ∪ T) Q R X := by
  have pay := epmms_takes_of_subset u t.nn a P (P ∪ T) subset_union_left f.first
  rcases commonForce t.nn t.idx t.demand t.reject f.ac.close.ab.bc.ab pay f.second f.third with z|z|z
  · exact z
  · exact False.elim ((z.low t.nn t.idx).not_ge h)
  exact False.elim ((z.flip.low t.nn t.idx).not_ge h)

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

lemma Test.only (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (r : worth (u b) X ≤ worth (u b) R) :
    worth (u b) P + worth (u b) T < worth (u b) X := by
  rw [← worth_add _ f.separate]
  exact (t.fixed f r).low t.nn t.idx

lemma Test.cost (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (W : Goods m) (sw : W ⊆ R)
    (small : ∀ j ∈ W, 3 * u b j ≤ worth (u b) T)
    (fit : worth (u b) (R \ W) ≤ worth (u b) X) :
    worth (u b) R < worth (u b) X := by
  by_contra! h
  have guard := t.only f h
  obtain ⟨j,hj,w⟩ := epmms_low_residual_gap u t.nn a b c i t.idx P (Q ∪ T) R X W
    (t.fixed f.ab h).flip sw fit
  linarith only [guard,w,small j hj]

lemma Test.move (t : Test u a b c i X) (f : Loose u a P Q R X T) (sub : S ⊆ T)
    (p : worth (u b) (P ∪ S) < worth (u b) X) (q : worth (u b) Q < worth (u b) X) :
    worth (u b) (Q ∪ S) < worth (u b) X := by
  have high := t.above (f.add t.nn sub) p q
  exact (t.force (f.ab.add t.nn sub) high.le).low t.nn t.idx

lemma Test.combine (t : Test u a b c i X) (f : Loose u a P Q R X T) (sub : S ⊆ T)
    (sub' : U ⊆ T \ S) (p : worth (u b) (P ∪ S) < worth (u b) X)
    (q : worth (u b) (Q ∪ U) < worth (u b) X) :
    worth (u b) (P ∪ (S ∪ U)) < worth (u b) X := by
  have high := t.above ((f.add t.nn sub).ab.add t.nn sub') q p
  have z := (t.force ((f.add t.nn sub).add t.nn sub') high.le).low t.nn t.idx
  rwa [union_assoc] at z

lemma Test.single (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (p : worth (u b) P < worth (u b) X) (q : worth (u b) Q < worth (u b) X)
    (r : worth (u b) R < worth (u b) X)
    (large : ∀ j ∈ T, u b j ≤ u b g) :
    worth (u b) X ≤ worth (u b) P + u b g := by
  by_contra! bad
  have each (j) (hj : j ∈ T) : worth (u b) (Q ∪ {j}) < worth (u b) X := by
    have z := singleton_subset_iff.mpr hj
    apply t.move f z _ q
    rw [worth_add _ (f.separate.mono_right z),SortedBins.priceOne]
    linarith only [large j hj,bad]
  have all : ∀ S ⊆ T, worth (u b) (P ∪ S) < worth (u b) X := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using (fun (_ : (∅ : Goods m) ⊆ T) => p)
    | @insert j S js ih =>
      intro sub
      obtain ⟨jT,st⟩ := insert_subset_iff.mp sub
      rw [show insert j S = S ∪ {j} by simp]
      exact t.combine f st (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨jT,js⟩)) (ih st) (each j jT)
  exact (all T Subset.rfl).not_ge (t.above f.ac r q).le

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

structure Top (v : Fin m → ℝ) (Y T : Goods m) (g : Fin m) : Prop where
  sub : T ⊆ Y
  mem : g ∈ T
  top : ∀ j ∈ T, v j ≤ v g
  fine : ∀ j ∈ Y \ T, 3 * v j ≤ worth v (T \ {g})

lemma Test.lower (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Top (u b) Y T g) (h : worth (u b) (R \ Y) ≤ worth (u b) X) :
    worth (u b) R < worth (u b) X := by
  apply t.cost f (R ∩ Y) inter_subset_left
  · intro j w
    exact (top.fine j (mem_sdiff.mpr ⟨(mem_inter.mp w).2,
      disjoint_left.mp f.ac.separate (mem_inter.mp w).1⟩)).trans
        (worth_mon _ (t.nn b) sdiff_subset)
  apply le_trans _ h
  apply worth_mon _ (t.nn b)
  intro j k
  simp only [mem_inter,mem_sdiff] at k ⊢
  tauto

lemma Test.pivot (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Top (u b) Y T g) (p : worth (u b) (P \ Y) ≤ worth (u b) X)
    (q : worth (u b) (Q \ Y) ≤ worth (u b) X)
    (r : worth (u b) (R \ Y) ≤ worth (u b) X) :
    worth (u b) X < worth (u b) (P \ Y) + u b g := by
  have lt := t.single f (t.lower f.ac top p) (t.lower f.ab.ac top q) (t.lower f top r) top.top
  have sub := singleton_subset_iff.mpr top.mem
  have hi : worth (u b) X ≤ worth (u b) (P ∪ {g}) := by
    rwa [worth_add _ (f.separate.mono_right sub),SortedBins.priceOne]
  by_contra! bad
  apply hi.not_gt
  apply t.cost (f.add t.nn sub).ac (P ∩ Y) (inter_subset_left.trans subset_union_left)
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

lemma Test.noCut (t : Test u a b c i X) (h : hardAt u b P Q R X)
    (sub : D ⊆ Q ∪ R) (cost : worth (u b) X ≤ worth (u b) D) :
    worth (u b) Q + worth (u b) R < worth (u b) X + worth (u b) D := by
  by_contra! bad
  have high : worth (u b) X ≤ worth (u b) ((Q ∪ R) \ D) := by
    have sum := worth_diff (u b) sub
    rw [worth_add _ h.1.ab.bc.dj] at sum
    linarith only [bad,sum]
  have l := (h.low t.nn t.idx).le
  have dub := upperPair t.nn t.idx b
    (h.1.ab.bc.replace disjoint_sdiff (union_sdiff_of_subset sub))
    (l.trans cost) (l.trans high) cost high
  exact h.2.2.2.2.2 (by rwa [union_comm,← union_sdiff_of_subset sub])

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

def free (u : Fin 4 → Fin m → ℝ) (a : Fin 4) (X Y T : Goods m) :=
  ∀ D E F, four D E F (X ∪ Y) →
    worth (u a) D < worth (u a) Y → worth (u a) E < worth (u a) Y →
    worth (u a) F < worth (u a) Y →
    ∃ P Q R, Loose u a P Q R X T ∧ P \ Y = D ∧ Q \ Y = E ∧ R \ Y = F

lemma joinPair (p : four D E F (X ∪ Y)) (dj : Disjoint X Y) :
    four D (E ∪ F) X Y := by
  intro j
  have h := p j
  have z : j ∈ X → j ∉ Y := fun w => disjoint_left.mp dj w
  simp only [mem_union] at h ⊢
  grind

lemma Test.less (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Top (u b) Y T g) (must : worth (u b) X < worth (u b) Y + u b g)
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

lemma Test.allBelow (t : Test u a b c i X) (f : Loose u a P Q R X T)
    (top : Top (u b) Y T g) (must : worth (u b) X < worth (u b) Y + u b g)
    (p : four D E F (X ∪ Y)) (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (ay : worth (u a) Y ≤ worth (u a) X) (price : prices u b a X Y)
    (da : worth (u a) D < worth (u a) Y) (d : P \ Y = D) :
    worth (u b) D < worth (u b) X :=
  t.less f top must p dj yx (fun hd =>
    ((da.trans_le ay).not_ge (price.1 _ _ (joinPair p dj) hd).le)) d

lemma Test.core (t : Test u a b c i X) (top : Top (u b) Y T g)
    (must : worth (u b) X < worth (u b) Y + u b g)
    (dj : Disjoint X Y) (yx : worth (u b) Y ≤ worth (u b) X)
    (ay : worth (u a) Y ≤ worth (u a) X) (price : prices u b a X Y)
    (freeA : free u a X Y T)
    (p : four D E F (X ∪ Y))
    (da : worth (u a) D < worth (u a) Y) (ea : worth (u a) E < worth (u a) Y)
    (fa : worth (u a) F < worth (u a) Y) :
    worth (u b) X < worth (u b) D + u b g := by
  obtain ⟨P,Q,R,f,d,q,r⟩ := freeA D E F p da ea fa
  have h := t.allBelow f top must p dj yx ay price da d
  have i := t.allBelow f.ab top must p.ab dj yx ay price ea q
  have j := t.allBelow f.ac top must p.ab.bc.ab dj yx ay price fa r
  subst D E F
  exact t.pivot f top h.le i.le j.le

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

def appears (v : Fin m → ℝ) (X Y D : Goods m) :=
  ∃ E F, four D E F (X ∪ Y) ∧ worth v D < worth v Y ∧
    worth v E < worth v Y ∧ worth v F < worth v Y

lemma Test.halves (t : Test u a b c i X) (top : Top (u b) Y T g)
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
  have cr := t.core top must dj yx ay price freeA p.bc.ab lf ld le
  have ca := t.core top must dj yx ay price freeA v li lj lk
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

lemma Test.must (t : Test u a b c i X) (top : Top (u b) Y T g)
    (freeA : free u a X Y T) (p : four D E F (X ∪ Y))
    (aa : worth (u a) D < worth (u a) Y ∧ worth (u a) E < worth (u a) Y ∧
      worth (u a) F < worth (u a) Y)
    (bb : worth (u b) D < worth (u b) Y ∧ worth (u b) E < worth (u b) Y ∧
      worth (u b) F < worth (u b) Y) (yx : worth (u b) Y ≤ worth (u b) X) :
    worth (u b) X < worth (u b) Y + u b g := by
  obtain ⟨P,Q,R,f,rfl,rfl,rfl⟩ := freeA D E F p aa.1 aa.2.1 aa.2.2
  have high := t.pivot f top (bb.1.le.trans yx) (bb.2.1.le.trans yx) (bb.2.2.le.trans yx)
  exact high.trans (add_lt_add_left bb.1 _)

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

namespace E3130.Reserve
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a b c i : Fin 4}
    {A B C D E F H P Q R S T U V W X Y Z : Goods m} {δ : ℝ} {g : Fin m}

open SortedBins
lemma showSplit {v : Fin m → ℝ} (nn : ∀ j, 0 ≤ v j)
    (p : four A B X Y) (ab : Disjoint U V)
    (da : worth v (A \ U) < worth v Y)
    (db : worth v (B \ V) < worth v Y)
    (low : worth v ((A ∩ U) ∪ (B ∩ V)) < worth v Y)
    (sw : worth v ((A \ U) ∪ (B ∩ V)) < worth v Y) :
    ∃ D ⊆ A, appears v X Y D ∧ appears v X Y (A \ D) := by
  have cheap := (worth_mon _ nn (show A ∩ U ⊆ (A ∩ U) ∪ (B ∩ V) from subset_union_left)).trans_lt low
  refine ⟨A ∩ U,inter_subset_left,⟨B \ V,(A \ U) ∪ (B ∩ V),?_,cheap,db,sw⟩,?_⟩
  · intro j
    have t := p j
    simp only [mem_union,mem_sdiff,mem_inter]
    grind
  rw [show A \ (A ∩ U) = A \ U by ext; simp]
  refine ⟨B \ V,(A ∩ U) ∪ (B ∩ V),?_,da,db,low⟩
  intro j
  have t := p j
  simp only [mem_union,mem_sdiff,mem_inter]
  grind

def eitherSplit (v : Fin m → ℝ) (A B X Y : Goods m) :=
  (∃ D ⊆ A, appears v X Y D ∧ appears v X Y (A \ D)) ∨
  (∃ D ⊆ B, appears v X Y D ∧ appears v X Y (B \ D))

lemma splitOne {v : Fin m → ℝ} (s : screen v (worth v Y) (A ∪ B) A B)
    (p : four A B X Y) (ab : Disjoint U V)
    (u0 : lowGap v (worth v Y) (A ∪ B) U) (v0 : lowGap v (worth v Y) (A ∪ B) V)
    (low : worth v ((A ∩ U) ∪ (B ∩ V)) < worth v Y) :
    eitherSplit v A B X Y := by
  have da := remLow s p.dj rfl u0
  have db := remLow s.rev p.dj.symm (union_comm B A) v0
  let L := (A \ U) ∪ (B ∩ V)
  let M := (B \ V) ∪ (A ∩ U)
  have sub : L ⊆ A ∪ B := union_subset_union sdiff_subset inter_subset_left
  have d : Disjoint L U := disjoint_union_left.mpr ⟨sdiff_disjoint,
    ab.symm.mono_left inter_subset_right⟩
  rcases u0.jump L sub d with lt|gt
  · exact .inl (showSplit s.nn p ab da db low lt)
  have h : L ∪ M = A ∪ B := by
    ext j
    simp only [L,M,mem_union,mem_sdiff,mem_inter]
    tauto
  have dd : Disjoint L M := by
    refine disjoint_left.mpr ?_
    intro j k l
    have n := p j
    simp only [L,M,mem_union,mem_sdiff,mem_inter] at k l
    grind
  rw [← h,worth_add _ dd] at gt
  apply Or.inr
  apply showSplit s.nn p.ab ab.symm db da
  · rwa [union_comm]
  change worth v M < worth v Y
  linarith only [gt]

lemma splitBoth {v : Fin m → ℝ} (s : screen v (worth v Y) (A ∪ B) A B)
    (p : four A B X Y) : eitherSplit v A B X Y := by
  obtain ⟨U,V,ab,u0,v0⟩ := s.pair
  have lt (J : Goods m) (l : lowGap v (worth v Y) (A ∪ B) J) :
      worth v (A ∩ J) + worth v (B ∩ J) < worth v Y := by
    rw [← worth_add _ (p.dj.mono inter_subset_left inter_subset_left)]
    exact (worth_mon _ s.nn (union_subset inter_subset_right inter_subset_right)).trans_lt l.low
  have eq (K N : Goods m) :
      worth v ((A ∩ K) ∪ (B ∩ N)) = worth v (A ∩ K) + worth v (B ∩ N) :=
    worth_add _ (p.dj.mono inter_subset_left inter_subset_left)
  by_cases h : worth v ((A ∩ U) ∪ (B ∩ V)) < worth v Y
  · exact splitOne s p ab u0 v0 h
  apply splitOne s p ab.symm v0 u0
  rw [eq] at h ⊢
  linarith only [h,lt U u0,lt V v0]

end E3130.Reserve

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Obstacle E3130.Spare E3130.Ordering E3130.Sieve

open E3130.Reserve E3130.SortedBins

theorem epmms_sorted_reserve_obstruction {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin 4) (e : indexed a b c i)
    (X Y : Goods m) (o : sortedIn u X Y) (ta : trapped u a X Y) (tb : trapped u b X Y)
    (ab : prices u a b X Y) (ba : prices u b a X Y) (h : insists u a b X)
    (T : Goods m) (g : Fin m) (top : Top (u b) Y T g) :
    ¬ free u a X Y T := by
  intro fa
  obtain ⟨D,E,F,p,aa,bb,dj,ay,yx,nx⟩ := together hu e o ta tb ab
  have t : Test u a b c i X := ⟨hu,e,h,nx⟩
  have must := t.must top fa p aa bb yx
  obtain ⟨A,B,r⟩ := ta.2.1
  have r' : drawn u a X Y B A := ⟨r.1.ab,r.2.2,r.2.1⟩
  obtain ⟨s,_⟩ := screenOf hu (swapIndex e) r.1 o (ta.2.2.1 _ _ r).1 (ta.2.2.1 _ _ r').1 ta
  rcases splitBoth s r.1 with ⟨C,z,k,l⟩|⟨C,z,k,l⟩
  · exact t.halves top must dj yx ay ba fa r.1 (ab.1 _ _ r'.1 r'.2.1) z k l
  exact t.halves top must dj yx ay ba fa r'.1 (ab.1 _ _ r.1 r.2.1) z k l
