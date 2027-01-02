import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinPrivateMarkets
import AFTD.Kb.GameTheoryEconomics.EfxTwinExclusiveReserves
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction

/-!
# efx_twin_high_seat

Topic: fair_division   Node: f96d775dada4

Provenance: helper lemma. OP-7, IN-3967. Keep the twin row in a partial seating with a spare. Reuse EfxThreeFree.exclusive, EfxThreeFree.improve and the four-set bound from efx_twin_three_reserves.

There are three positive additive helper rows and two copies of a positive additive row w. R,A,B,T partition all goods. Call three sets free if two different helpers can divide their complement in mutual EFX covering each deletion of all three sets. No free triple is entirely above K=w(T) for w. Both A,B are above K. The peak M of a row means its largest full value for A,B,T. Let X,Y be disjoint subsets of R with w(X)>K and one helper j passing all deletion comparisons at Y against X,A,B,T. Suppose in every seating realizing the free triple A,B,T the missing helper prefers a deletion of an occupied seat to her peak. Suppose at least one good of R is outside X and Y. If another helper i at X covers all deletions of A,B then both i and the third helper value some deletion of X strictly above their own peak.
-/

set_option maxHeartbeats 1200000
namespace EfxSpare
open Finset EfxTwin EfxThreeFree
variable {m : ℕ} {u : Rows m} {w : Row m} {R T A B X Y L : Bag m} {i j k : I} {g : Fin m}

lemma spareSplit (reg : Region R A B T) (sub : X ∪ Y ⊆ R)
    (xy : Disjoint X Y) (gg : g ∈ R \ (X ∪ Y)) :
    Split R X (R \ X) ∧ Pack (R \ X) T A B X ∧ g ∈ R \ X ∧ Y ⊆ (R \ X).erase g := by
  have s : Split R X (R \ X) :=
    ⟨disjoint_sdiff_self_right,union_sdiff_of_subset (subset_union_left.trans sub)⟩
  have e := packRev (packRot (packA (packRot (packRot (reg.cut s)))))
  refine ⟨s,e,?_,?_⟩
  · exact mem_sdiff.mpr ⟨(mem_sdiff.mp gg).1,
      fun h => (mem_sdiff.mp gg).2 (mem_union_left _ h)⟩
  exact subset_erase.mpr ⟨subset_sdiff.mpr ⟨subset_union_right.trans sub,xy.symm⟩,
    fun h => (mem_sdiff.mp gg).2 (mem_union_right _ h)⟩

/-- A high reserve beside an occupied seat with a spare lets the holder cut
the remaining market into two sides covering the three high sets. -/
lemma paidCut (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : EfxTwin.V w T < EfxTwin.V w A) (cb : EfxTwin.V w T < EfxTwin.V w B)
    (cx : EfxTwin.V w T < EfxTwin.V w X) (e : Pack L T A B X)
    (gl : g ∈ L) (ys : Y ⊆ L.erase g) (jy : OK (u j) Y X A B T) :
    OK (u j) L T A B X ∧ ∃ P Q, Split (L ∪ T) P Q ∧
      Covers (u j) P A B X ∧ Covers (u j) Q A B X := by
  have cv {D : Bag m} (s : Y ⊆ D) : Covers (u j) D A B X :=
    ⟨pass_shrink (hu j) jy.2.1 s Subset.rfl,pass_shrink (hu j) jy.2.2.1 s Subset.rfl,
      pass_shrink (hu j) jy.1 s Subset.rfl⟩
  have yl := ys.trans (erase_subset _ _)
  refine ⟨⟨pass_shrink (hu j) jy.2.2.2 yl Subset.rfl,cv yl⟩,
    improve (hu j) e ?_ g gl (cv ys)⟩
  intro p hp cov easy
  have s : Split (L ∪ T) (L.erase p) (insert p T) := by
    simpa [union_comm T L] using (Split.move (S:=T ∪ L) ⟨e.1.symm,rfl⟩ hp).rev
  exact noFour hu hw cap (S:=L.erase p) ⟨j,_,_,_,_,recut e s,⟨easy,cov⟩,
    sm hw (ssubset_insert (disjoint_left.mp e.1 hp)),ca,cb,cx⟩

lemma wantsHigh (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : EfxTwin.V w T < EfxTwin.V w A) (cb : EfxTwin.V w T < EfxTwin.V w B)
    (cx : EfxTwin.V w T < EfxTwin.V w X) (e : Pack L T A B X)
    (sp : Split R X L) (reg : Region R A B T) (bl : Block u A B T) (d : Apart i j k)
    (jl : OK (u j) L T A B X) (bc : ∃ P Q, Split (L ∪ T) P Q ∧
      Covers (u j) P A B X ∧ Covers (u j) Q A B X)
    (ic : Covers (u i) X A B X) :
    peaks u A B T k < price (u k) ∅ X := by
  obtain ⟨it,il⟩ := exclusive hu hw cap e ca cb cx jl d.1 bc
  obtain ⟨hi,p⟩ := adv (hu i) it il X ic
  have two : Two u i j X L A B T :=
    ⟨d.1,reg.cut sp,⟨p,ic.1,ic.2.1,pass_le (hu i) hi.le⟩,
      jl.2.2.2,jl.2.1,jl.2.2.1,jl.1⟩
  obtain ⟨-,low⟩ := exclusive hu hw cap e ca cb cx jl d.2.2.symm bc
  by_contra! bad
  obtain ⟨D,md,z,hz,big⟩ := bl i j k X L d two
  rcases mem_insert.mp md with rfl|eq
  · exact big.not_ge ((erasePrice hz).trans bad)
  rw [mem_singleton.mp eq] at hz big
  have small := (cost_peak (A:=A) (B:=B) (T:=T) (hu k)).trans big.le
  have ab := (payCosts (hu k) ((sm (hu k)).monotone (empty_subset _))).mp small
  exact low z hz ⟨ab.1,ab.2,fun _ hx => (erasePrice hx).trans (bad.trans big.le)⟩

lemma highBoth (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : EfxTwin.V w T < EfxTwin.V w A) (cb : EfxTwin.V w T < EfxTwin.V w B)
    (cx : EfxTwin.V w T < EfxTwin.V w X) (reg : Region R A B T) (bl : Block u A B T)
    (d : Apart i j k) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (gg : g ∈ R \ (X ∪ Y)) (ic : Covers (u i) X A B X) (jy : OK (u j) Y X A B T) :
    peaks u A B T i < price (u i) ∅ X ∧ peaks u A B T k < price (u k) ∅ X := by
  obtain ⟨sp,e,gl,ys⟩ := spareSplit reg sub xy gg
  obtain ⟨jl,bc⟩ := paidCut hu hw cap ca cb cx e gl ys jy
  have z := wantsHigh hu hw cap ca cb cx e sp reg bl d jl bc ic
  have pay : costs u A B k ≤ EfxTwin.V (u k) X := (cost_peak (hu k)).trans
    (z.le.trans (priceLe ((sm (hu k)).monotone (empty_subset _)) (pass_le (hu k) le_rfl)))
  have ab := (payCosts (hu k) ((sm (hu k)).monotone (empty_subset _))).mp pay
  exact ⟨wantsHigh hu hw cap ca cb cx e sp reg bl ⟨d.2.2.symm,d.2.1.symm,d.1.symm⟩ jl bc
    ⟨ab.1,ab.2,pass_le (hu k) le_rfl⟩,z⟩
end EfxSpare
open Finset EfxTwin EfxThreeFree EfxSpare

theorem efx_twin_high_seat {m : ℕ} {u : Rows m} {w : Row m} {R A B T X Y : Bag m} {i j k : I}
    (hu : ∀ i, Pos (u i)) (hw : Pos w) (cap : Cap u w (EfxTwin.V w T))
    (ca : EfxTwin.V w T < EfxTwin.V w A) (cb : EfxTwin.V w T < EfxTwin.V w B)
    (reg : Region R A B T) (bl : Block u A B T)
    (d : Apart i j k) (xy : Disjoint X Y) (sub : X ∪ Y ⊆ R)
    (spare : (R \ (X ∪ Y)).Nonempty) (ia : Pass (u i) X A) (ib : Pass (u i) X B)
    (jy : OK (u j) Y X A B T) (cx : EfxTwin.V w T < EfxTwin.V w X) :
    peaks u A B T i < price (u i) ∅ X ∧ peaks u A B T k < price (u k) ∅ X := by
  obtain ⟨g,gg⟩ := spare
  exact highBoth hu hw cap ca cb cx reg bl d xy sub gg ⟨ia,ib,pass_le (hu i) le_rfl⟩ jy
