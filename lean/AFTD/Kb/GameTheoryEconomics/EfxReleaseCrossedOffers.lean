import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_crossed_offers

Topic: fair_division   Node: d97a34dcf1ec

Provenance: helper lemma. OP-7, IN-4063. From the question after experiment 103955, using minimal wanted subsets twice at the initial payments. Compare the interchangeable options in efx_terminal_pair_options and the vacancy proof in arXiv:2612.45371 §3. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

With positive additive values u on Fin n and Fin m and agent e, call X occupied if it partitions all goods disjointly, every seat other than X e is nonempty, and the other agents pass every single deletion from these occupied seats. Suppose X is occupied and a regular agent fails a deletion from the free pile X e. There exist occupied tables Y and Z and regular agents h and i, each distinct from e, possibly equal to each other, with all the following properties. Both Y and Z Pareto improve the regular payments from X, with no regular loss and at least one strict gain in each table relative to X. The seat Y h is a proper subset of X e. For each j distinct from e and h, Y j equals X j. Also Z i is contained in Y e, and Y i is contained in Z e. Every j distinct from e and i has Z j equal to Y j.
-/

set_option maxHeartbeats 1500000
open Finset EfxTwin
namespace EfxRelease
variable {n m : ℕ}

def scopeTest (f : Fin n → Bag m → ℝ) (e : Fin n) (X : Table n m) :=
  ∃ i, i ≠ e ∧ f i (X i) ≤ f i (X e)
def scopeBest (f : Fin n → Bag m → ℝ) (u : Row n m) (e : Fin n) (X : Table n m) :=
  occupied u e X ∧ scopeTest f e X ∧
  ∀ Y, occupied u e Y → scopeTest f e Y → gains u e X Y → False
variable {u : Row n m} {e i : Fin n} {X Y : Table n m} {B : Bag m}

lemma bid_again (occ : occupied u e Y) (hu : ∀ i g, 0 < u i g)
    (sub : B ⊆ Y e) (cl : clear u e X B) (ie : i ≠ e)
    (win : val u i (X i) < val u i B)
    (up : ∀ j, j ≠ e → val u j (X j) ≤ val u j (Y j))
    (pass : ∀ j, j ≠ e → cap u e Y j (X j)) :
    ∃ Z, occupied u e Z ∧ gains u e X Z ∧ Z i = B ∧ Y i ⊆ Z e ∧
      (∀ j, j ≠ e → j ≠ i → Z j = Y j) := by
  classical
  let Z : Table n m := fun j => if j = e then (Y e \ B) ∪ Y i else
    if j = i then B else Y j
  have ye : Z e = (Y e \ B) ∪ Y i := if_pos rfl
  have yi : Z i = B := by simp [Z,ie]
  have same (j) (je : j ≠ e) (ji : j ≠ i) : Z j = Y j := by simp [Z,je,ji]
  have high : val u i (X i) < val u i (Z i) := by rwa [yi]
  have rise (j) (je : j ≠ e) : val u j (X j) ≤ val u j (Z j) := by
    by_cases ji : j = i
    · subst j;exact high.le
    rw [same _ je ji]
    exact up j je
  have dis := occ.1.1
  have far (j) (je : j ≠ e) : Disjoint (Z e) (Z j) := by
    rw [ye]
    by_cases ji : j = i
    · subst j
      rw [yi]
      exact disjoint_union_left.mpr ⟨sdiff_disjoint,(dis _ _ ie).mono_right sub⟩
    rw [same _ je ji]
    exact disjoint_union_left.mpr
      ⟨(dis _ _ je.symm).mono_left sdiff_subset,dis _ _ (Ne.symm ji)⟩
  refine ⟨Z,⟨⟨?_,?_⟩,?_,?_⟩,⟨rise,i,ie,high⟩,yi,by rw [ye]; exact subset_union_right,same⟩
  · intro a b ab
    by_cases ae : a = e
    · subst a;exact far _ ab.symm
    by_cases be : b = e
    · subst b;exact (far _ ab).symm
    by_cases ai : a = i
    · subst a
      rw [yi,same _ be ab.symm]
      exact (dis _ _ (Ne.symm be)).mono_left sub
    rw [same _ ae ai]
    by_cases bi : b = i
    · subst b
      rw [yi]
      exact (dis _ _ ae).mono_right sub
    rw [same _ be bi]
    exact dis _ _ ab
  · intro g
    obtain ⟨j,gj⟩ := occ.1.2 g
    by_cases je : j = e
    · subst j
      by_cases gb : g ∈ B
      · exact ⟨i,by rwa [yi]⟩
      exact ⟨e,by rw [ye]; exact mem_union_left _ (mem_sdiff.mpr ⟨gj,gb⟩)⟩
    by_cases ji : j = i
    · subst j
      exact ⟨e,by rw [ye]; exact mem_union_right _ gj⟩
    exact ⟨j,by rwa [same _ je ji]⟩
  · intro j je
    by_cases ji : j = i
    · subst j
      by_contra no
      have eq := not_nonempty_iff_eq_empty.mp no
      rw [eq] at high
      exact not_lt_of_ge (monotone hu i (empty_subset (X i))) high
    rw [same _ je ji]
    exact occ.2.1 j je
  · intro a ae b be g gb
    refine le_trans ?_ (rise _ ae)
    by_cases bi : b = i
    · subst b
      rw [yi] at gb ⊢
      exact cl a ae g gb
    rw [same _ be bi] at gb ⊢
    exact pass a ae b be g gb

lemma first_offer (oc : occupied u e X) (hu : ∀ i g, 0 < u i g)
    (bad : ¬clear u e X (X e)) :
    ∃ Y, occupied u e Y ∧ gains u e X Y ∧ wanted u e X (Y e) ∧
      (∀ j, j ≠ e → cap u e Y j (X j)) ∧
      ∃ h, h ≠ e ∧ Y h ⊂ X e ∧ ∀ j, j ≠ e → j ≠ h → Y j = X j := by
  classical
  unfold clear EfxTwin.Pass at bad
  push Not at bad
  obtain ⟨a,ae,g,ge,gt⟩ := bad
  obtain ⟨D,ds,cl,h,he,win⟩ := releaseTrim (u:=u) (e:=e) (X:=X)
    (D:=(X e).erase g) ⟨a,ae,gt⟩
  have dp : D ⊂ X e := Finset.ssubset_of_subset_of_ssubset ds (erase_ssubset ge)
  obtain ⟨Y,oy,inc,yh,ye,same,_⟩ := releaseTake oc hu dp.1 cl he win
  have sub : X h ⊂ Y e := by
    rw [ye]
    refine ⟨subset_union_right,?_⟩
    intro le
    exact disjoint_left.mp (oc.1.1 _ _ he.symm) ge
      (le (mem_union_left _ (mem_sdiff.mpr ⟨ge,notMem_mono ds (notMem_erase _ _)⟩)))
  refine ⟨Y,oy,inc,⟨h,he,EfxTwin.sm (hu h) sub⟩,?_,h,he,by rwa [yh],same⟩
  intro j je i ie
  by_cases ih : i = h
  · subst i;rw [yh];exact cl j je
  rw [same _ ie ih]
  exact oc.2.2 j je i ie
end EfxRelease

open Finset EfxTwin EfxRelease

theorem efx_release_crossed_offers {n m : ℕ} {u : EfxRelease.Row n m} {e : Fin n}
    {X : EfxRelease.Table n m} (hu : ∀ i g, 0 < u i g)
    (oc : occupied u e X) (bad : ¬ clear u e X (X e)) :
    ∃ (Y Z : EfxRelease.Table n m) (h i : Fin n), h ≠ e ∧ i ≠ e ∧
      occupied u e Y ∧ occupied u e Z ∧ gains u e X Y ∧ gains u e X Z ∧
      Y h ⊂ X e ∧ (∀ j, j ≠ e → j ≠ h → Y j = X j) ∧
      Z i ⊆ Y e ∧ Y i ⊆ Z e ∧ (∀ j, j ≠ e → j ≠ i → Z j = Y j) := by
  obtain ⟨Y,oy,inc,w,pass,h,he,rel,same⟩ := first_offer oc hu bad
  obtain ⟨B,sub,cl,i,ie,win⟩ := releaseTrim w
  obtain ⟨Z,oz,im,zi,le,eq⟩ := bid_again oy hu sub cl ie win inc.1 pass
  exact ⟨Y,Z,h,i,he,ie,oy,oz,inc,im,rel,same,by rwa [zi],le,eq⟩
