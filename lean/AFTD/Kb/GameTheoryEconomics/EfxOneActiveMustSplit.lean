import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.EfxThreeHalfFloorReduction

/-!
# efx_one_active_must_split

Topic: fair_division   Node: 54829e605ad9

Provenance: helper lemma. OP-7, IN-3918. A necessary split for the one-active case of efx_twin_coverage_of_one_active.

Let R,T be disjoint sets of goods with T nonempty. Three helpers a,b,c have positive additive values with distinct subset sums in each row. The prescribed floors exceed the values of T to a and b and equal the value of T to c. No floor is attained by any subset of R for that row. Helpers a,b can divide R in mutual EFX strictly above their floors. In every such division by any two helpers the missing helper values an occupied deletion strictly above her floor. Whenever any two helpers receive disjoint parts of R in mutual EFX meeting their floors, for every unused good g of R at least one helper fails a deletion test against T with g added. In every complete EFX division of R and T among the three meeting these floors, each bundle misses at least one good of T.
-/

namespace EfxSpare
open EfxTwin EfxThreeFree Finset
variable {m : ℕ} {u : Rows m} {F : I → ℝ} {R T X Y Z : Bag m} {a b c i j k : I}

structure ActiveData (u : Rows m) (F : I → ℝ) (R T : Bag m) (a b c : I) : Prop where
  apart : Apart a b c
  pos : ∀ r, Pos (u r)
  inj : ∀ r, Function.Injective (EfxTwin.V (u r))
  nt : T.Nonempty
  dt : Disjoint R T
  first : EfxTwin.V (u a) T < F a
  second : EfxTwin.V (u b) T < F b
  third : EfxTwin.V (u c) T = F c
  miss : ∀ r P, P ⊆ R → EfxTwin.V (u r) P ≠ F r
  start : ∃ P Q, Support u R F a b P Q
  block : ∀ i j k P Q, Apart i j k → Support u R F i j P Q → F k < score (u k) P Q
  omission : Omit u F R T

lemma ActiveData.higher (h : ActiveData u F R T a b c) (i : I) : EfxTwin.V (u i) T ≤ F i := by
  rcases EfxThird.all3 h.apart.1 h.apart.2.1 h.apart.2.2 i with rfl|rfl|rfl
  · exact h.first.le
  · exact h.second.le
  exact h.third.le

lemma ActiveData.split (h : ActiveData u F R T a b c) (d : Apart i j k)
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) (tot : X ∪ Y ∪ Z = R ∪ T)
    (x : Take u F i X Y) (xp : Pass (u i) X Z) (y : Take u F j Y X) (yp : Pass (u j) Y Z)
    (z : Take u F k Z X) (zp : Pass (u k) Z Y) : ¬ T ⊆ Z := by
  intro tz
  have dt := h.dt
  have sub : X ∪ Y ⊆ R := by
    intro g hg
    have t : g ∈ R ∪ T := tot ▸ mem_union_left Z hg
    exact (mem_union.mp t).resolve_right fun l =>
      disjoint_left.mp (disjoint_union_left.mpr ⟨xz,yz⟩) hg (tz l)
  have e : Z = T := by
    apply Subset.antisymm _ tz
    intro g hg
    by_contra no
    have t : g ∈ R ∪ T := tot ▸ mem_union_right (X ∪ Y) hg
    have gr : g ∈ R := (mem_union.mp t).resolve_right no
    have gg : g ∈ R \ (X ∪ Y) := mem_sdiff.mpr ⟨gr,fun l =>
      disjoint_left.mp (disjoint_union_left.mpr ⟨xz,yz⟩) l hg⟩
    exact h.omission i j X Y g d.1 xy sub gg x y
      (pass_shrink (h.pos i) xp Subset.rfl (insert_subset hg tz))
      (pass_shrink (h.pos j) yp Subset.rfl (insert_subset hg tz))
  subst Z
  have eq : X ∪ Y = R := by
    refine Subset.antisymm sub fun g hg => ?_
    have t : g ∈ X ∪ Y ∪ T := tot.symm ▸ mem_union_left T hg
    exact (mem_union.mp t).resolve_right (disjoint_left.mp dt hg)
  have hi := h.block i j k X Y d ⟨⟨xy,eq⟩,
    x.1.lt_of_ne (h.miss i X (subset_union_left.trans sub)).symm,
    y.1.lt_of_ne (h.miss j Y (subset_union_right.trans sub)).symm,x.2,y.2⟩
  have zero := (sm (h.pos k)).monotone (empty_subset T)
  exact hi.not_ge ((max_le (priceLe zero z.2) (priceLe zero zp)).trans (h.higher k))

end EfxSpare

open Finset EfxSpare EfxTwin EfxThreeFree

theorem efx_one_active_must_split {m : ℕ} {u : Rows m} {F : I → ℝ} {R T : Bag m} {a b c : I}
    (h : ActiveData u F R T a b c) (i j k : I) (X Y Z : Bag m)
    (d : Apart i j k) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (tot : X ∪ Y ∪ Z = R ∪ T)
    (x : Take u F i X Y) (xp : Pass (u i) X Z) (y : Take u F j Y X) (yp : Pass (u j) Y Z)
    (z : Take u F k Z X) (zp : Pass (u k) Z Y) :
    (¬ T ⊆ X) ∧ (¬ T ⊆ Y) ∧ (¬ T ⊆ Z) := by
  have ty : X ∪ Z ∪ Y = R ∪ T := by rwa [union_right_comm]
  have tx : Y ∪ Z ∪ X = R ∪ T := by rwa [union_comm _ X,← union_assoc]
  exact ⟨h.split ⟨d.2.2,d.1.symm,d.2.1.symm⟩ yz xy.symm xz.symm tx
      ⟨y.1,yp⟩ y.2 ⟨z.1,zp⟩ z.2 x xp,
    h.split ⟨d.2.1,d.1,d.2.2.symm⟩ xz xy yz.symm ty
      ⟨x.1,xp⟩ x.2 z zp y yp, h.split d xy xz yz tot x xp y yp z zp⟩
