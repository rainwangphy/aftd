import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxOffersCharityBound
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers

/-!
# efx_release_basis

Topic: fair_division   Node: c38a07ee3bd4

Provenance: helper lemma. OP-7, IN-4063. Compare efx_reserved_pile_iff, efx_hall_pile_start and the envy cycle argument used in finite_envy_cycle_improvement. Contrast arXiv:2102.10654 §4, arXiv:2612.45371 §7. Experiment 103668. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n,m,k with n+k+1 ≤ m, let u be strictly positive real values on Fin n by Fin m, and fix any agent e. Use the definitions of EfxRelease. A table X with best k u e X partitions all goods into nonempty occupied bundles for the agents other than e and a free pile X e of at least k+2 goods. The occupied bundles are mutually EFX. No other such table gives all occupied agents weakly more and one strictly more. There exists a table X with best k u e X. Moreover for every such table and every D contained in X e with |D|+k+1 ≤ |X e|, cheap u e X D holds, meaning that each occupied agent values D at most as highly as her own bundle.
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxDeficit
namespace EfxRelease
variable {n m : ℕ}
abbrev Row (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Table (n m : ℕ) := Fin n → Bag m
def val (u : Row n m) (i : Fin n) (B : Bag m) := EfxTwin.V (u i) B
def allGoods (X : Table n m) :=
  is_partial_allocation X ∧ ∀ g, ∃ i, g ∈ X i
def occupied (u : Row n m) (e : Fin n) (X : Table n m) :=
  allGoods X ∧ (∀ i, i ≠ e → (X i).Nonempty) ∧
  ∀ i, i ≠ e → ∀ j, j ≠ e → Pass (u i) (X i) (X j)
def gains (u : Row n m) (e : Fin n) (X Y : Table n m) :=
  (∀ i, i ≠ e → val u i (X i) ≤ val u i (Y i)) ∧
  ∃ i, i ≠ e ∧ val u i (X i) < val u i (Y i)
def best (k : ℕ) (u : Row n m) (e : Fin n) (X : Table n m) :=
  occupied u e X ∧ k+2 ≤ (X e).card ∧
  ∀ Y, occupied u e Y → k+2 ≤ (Y e).card → gains u e X Y → False
def cap (u : Row n m) (e : Fin n) (X : Table n m) (i : Fin n) (B : Bag m) :=
  ∀ j, j ≠ e → Pass (u i) B (X j)
def cheap (u : Row n m) (e : Fin n) (X : Table n m) (B : Bag m) :=
  ∀ i, i ≠ e → val u i B ≤ val u i (X i)
def clear (u : Row n m) (e : Fin n) (X : Table n m) (B : Bag m) :=
  ∀ i, i ≠ e → Pass (u i) (X i) B
def wanted (u : Row n m) (e : Fin n) (X : Table n m) (B : Bag m) :=
  ∃ i, i ≠ e ∧ val u i (X i) < val u i B
lemma monotone {u : Row n m} (hu : ∀ i g, 0 < u i g) (i : Fin n)
    {A B : Bag m} (ab : A ⊆ B) : val u i A ≤ val u i B :=
  rise (u:=u) (fun a g => (hu a g).le) i ab
end EfxRelease
set_option maxHeartbeats 1800000
open Finset EfxTwin
namespace EfxRelease
variable {n m k : ℕ}

lemma hasBest (hm : n+k+1 ≤ m) (u : Row n m) (hu : ∀ i g, 0 < u i g) (e : Fin n) :
    ∃ X, best k u e X := by
  classical
  let f : Fin n → Fin m := fun i => ⟨i.val,by omega⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (show i.val = j.val from congrArg (fun x : Fin m => x.val) eq)
  let W := (univ : Finset (Fin n)).erase e
  let P := (univ : Bag m) \ W.image f
  let Z : Table n m := fun i => if i = e then P else {f i}
  have ze : Z e = P := if_pos rfl
  have zi (i) (ne : i ≠ e) : Z i = {f i} := if_neg ne
  have nz (i) (ne : i ≠ e) : f i ∉ P := fun mem =>
    (mem_sdiff.mp mem).2 (mem_image.mpr ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩,rfl⟩)
  have occ : occupied u e Z := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro i j ij
      refine disjoint_left.mpr ?_
      intro g gi gj
      by_cases ie : i = e
      · subst i
        rw [ze] at gi
        rw [zi _ ij.symm] at gj
        exact nz _ ij.symm ((mem_singleton.mp gj) ▸ gi)
      rw [zi _ ie] at gi
      have eq := mem_singleton.mp gi
      by_cases je : j = e
      · subst j
        rw [ze] at gj
        exact nz _ ie (eq ▸ gj)
      rw [zi _ je] at gj
      exact ij (inj (eq.symm.trans (mem_singleton.mp gj)))
    · intro g
      by_cases gw : g ∈ W.image f
      · obtain ⟨i,iw,rfl⟩ := mem_image.mp gw
        exact ⟨i,by rw [zi _ (mem_erase.mp iw).1]; exact mem_singleton_self _⟩
      exact ⟨e,by rw [ze]; exact mem_sdiff.mpr ⟨mem_univ _,gw⟩⟩
    · intro i ie
      rw [zi _ ie]
      exact singleton_nonempty _
    intro i ie j je g gj
    rw [zi _ je] at gj ⊢
    rw [mem_singleton.mp gj,erase_singleton]
    exact monotone hu i (empty_subset (Z i))
  have sz : k+2 ≤ (Z e).card := by
    rw [ze]
    unfold P W
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,
      card_erase_of_mem (mem_univ _),card_univ,card_univ]
    simp only [Fintype.card_fin]
    have := e.isLt
    omega
  let D := univ.filter fun X : Table n m => occupied u e X ∧ k+2 ≤ (X e).card
  obtain ⟨X,hx,top⟩ := D.exists_max_image (fun Y => ∑ i ∈ W, val u i (Y i))
    ⟨Z,mem_filter.mpr ⟨mem_univ _,occ,sz⟩⟩
  obtain ⟨ox,sx⟩ := (mem_filter.mp hx).2
  refine ⟨X,ox,sx,?_⟩
  intro Y oy sy gain
  obtain ⟨le,i,ie,lt⟩ := gain
  apply not_lt_of_ge (top Y (mem_filter.mpr ⟨mem_univ _,oy,sy⟩))
  exact sum_lt_sum (fun j hj => le j (mem_erase.mp hj).1)
    ⟨i,mem_erase.mpr ⟨ie,mem_univ _⟩,lt⟩

variable {u : Row n m} {e i : Fin n} {X : Table n m} {B D : Bag m}

lemma releaseTrim (w : wanted u e X D) :
    ∃ B ⊆ D, clear u e X B ∧ wanted u e X B := by
  classical
  let C := D.powerset.filter (wanted u e X)
  obtain ⟨B,bm,mn⟩ := C.exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),w⟩⟩
  obtain ⟨bp,bw⟩ := mem_filter.mp bm
  have sub := mem_powerset.mp bp
  refine ⟨B,sub,?_,bw⟩
  intro a ae x xb
  by_contra! gt
  have sm : B.erase x ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),a,ae,gt⟩
  exact not_lt_of_ge (mn _ sm) (card_erase_lt_of_mem xb)

lemma releaseTake (occ : occupied u e X) (hu : ∀ i g, 0 < u i g)
    (sub : B ⊆ X e) (cl : clear u e X B) (ie : i ≠ e)
    (win : val u i (X i) < val u i B) :
    ∃ Y, occupied u e Y ∧ gains u e X Y ∧ Y i = B ∧ Y e = (X e \ B) ∪ X i ∧
      (∀ j, j ≠ e → j ≠ i → Y j = X j) ∧
      (Y e).card + B.card = (X e).card + (X i).card := by
  classical
  let Y : Table n m := fun j => if j = e then (X e \ B) ∪ X i else
    if j = i then B else X j
  have ye : Y e = (X e \ B) ∪ X i := if_pos rfl
  have yi : Y i = B := by simp [Y,ie]
  have same (j) (je : j ≠ e) (ji : j ≠ i) : Y j = X j := by simp [Y,je,ji]
  have high : val u i (X i) < val u i (Y i) := by rwa [yi]
  have rise (j) (je : j ≠ e) : val u j (X j) ≤ val u j (Y j) := by
    by_cases ji : j = i
    · subst j;exact high.le
    rw [same _ je ji]
  have dis := occ.1.1
  have far (j) (je : j ≠ e) : Disjoint (Y e) (Y j) := by
    rw [ye]
    by_cases ji : j = i
    · subst j
      rw [yi]
      exact disjoint_union_left.mpr ⟨sdiff_disjoint,(dis _ _ ie).mono_right sub⟩
    rw [same _ je ji]
    exact disjoint_union_left.mpr
      ⟨(dis _ _ je.symm).mono_left sdiff_subset,dis _ _ (Ne.symm ji)⟩
  refine ⟨Y,⟨⟨?_,?_⟩,?_,?_⟩,⟨rise,i,ie,high⟩,yi,ye,same,?_⟩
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
    exact occ.2.2 a ae b be g gb
  rw [ye,card_union_of_disjoint ((dis _ _ ie.symm).mono_left sdiff_subset),
    card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

lemma cover_two_less (hu : ∀ i g, 0 < u i g) (opt : best k u e X)
    (de : D ⊆ X e) (sz : D.card + k + 1 ≤ (X e).card) : cheap u e X D := by
  intro a ae
  by_contra! gt
  obtain ⟨B,bd,cl,i,ie,win⟩ := releaseTrim (show wanted u e X D from ⟨a,ae,gt⟩)
  obtain ⟨Y,oy,gain,_,_,_,count⟩ := releaseTake opt.1 hu (bd.trans de) cl ie win
  refine opt.2.2 Y oy ?_ gain
  have := card_le_card bd
  have := card_pos.mpr (opt.1.2.1 _ ie)
  omega
end EfxRelease

open EfxRelease

theorem efx_release_basis {n m k : ℕ} (hm : n+k+1 ≤ m)
    (u : EfxRelease.Row n m) (hu : ∀ i g, 0 < u i g) (e : Fin n) :
    (∃ X, best k u e X) ∧
      ∀ X, best k u e X → ∀ D ⊆ X e, D.card + k + 1 ≤ (X e).card → cheap u e X D := by
  exact ⟨hasBest hm u hu e, fun _ opt _ sub len => cover_two_less hu opt sub len⟩
