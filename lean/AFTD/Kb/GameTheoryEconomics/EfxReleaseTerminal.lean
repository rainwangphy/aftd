import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleasePricePeak
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_terminal

Topic: fair_division   Node: 89c05cd06e97

Provenance: helper lemma. OP-7, IN-4063. Experiments 103723, 103767, 103769, 103801. Compare efx_partial_replacement_barrier and efx_terminal_pair_options. Reuses the minimal wanted subset idea from arXiv:1907.04596 §2. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use EfxRelease with strictly positive real additive values u. A price peak X for omission e maximizes the occupied payments in the Pareto order among disjoint partitions with nonempty mutually EFX occupied bundles and enough value in the free pile X e for e to cover their single deletions. Given such X and any subset D of X e whose deletions every occupied agent covers, suppose e covers every occupied deletion with D and occupied row i strictly wants D. Then a table Y exists satisfying live u e i X D Y and stalled u e i X Y, with Y e failing some deletion price of X or D in row e. Row i takes D and still uses her original payment when testing the final pile. Every other occupied row who moves strictly improves from a low seat to a low seat costing i at most her original payment.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
set_option maxHeartbeats 1600000
open Finset EfxTwin EfxRelease
namespace EfxRelease

lemma takeBack {n m : ℕ} {u : Row n m} {e i : Fin n} {X Y : Table n m} {B D : Bag m}
    (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (ce : cap u e X e D) (st : live u e i X D Y) (low : ¬high u e X D (Y e))
    (sub : B ⊆ Y e) (cl : clear u e Y B) (gt : val u i (X i) < val u i B) : False := by
  classical
  let Z : Table n m := fun j => if j = e then (Y e \ B) ∪ Y i else
    if j = i then B else Y j
  have ze : Z e = (Y e \ B) ∪ Y i := if_pos rfl
  have zi : Z i = B := by simp [Z,ie]
  have same (j) (je : j ≠ e) (ji : j ≠ i) : Z j = Y j := by simp [Z,je,ji]
  have inc : val u i (X i) < val u i (Z i) := by rwa [zi]
  have dis := st.1.1.1
  have far (j) (je : j ≠ e) : Disjoint (Z e) (Z j) := by
    rw [ze]
    by_cases ji : j = i
    · subst j
      rw [zi]
      exact disjoint_union_left.mpr ⟨sdiff_disjoint,(dis _ _ ie).mono_right sub⟩
    rw [same _ je ji]
    exact disjoint_union_left.mpr
      ⟨(dis _ _ je.symm).mono_left sdiff_subset,dis _ _ (Ne.symm ji)⟩
  have returns : D ⊆ Z e := by
    rw [ze,st.2.1]
    exact subset_union_right
  have all : allGoods Z := by
    constructor
    · intro a b ab
      by_cases ae : a = e
      · subst a;exact far _ ab.symm
      by_cases be : b = e
      · subst b;exact (far _ ab).symm
      by_cases ai : a = i
      · subst a
        rw [zi,same _ be ab.symm]
        exact (dis _ _ (Ne.symm be)).mono_left sub
      rw [same _ ae ai]
      by_cases bi : b = i
      · subst b
        rw [zi]
        exact (dis _ _ ae).mono_right sub
      rw [same _ be bi]
      exact dis _ _ ab
    intro g
    obtain ⟨j,gj⟩ := st.1.1.2 g
    by_cases je : j = e
    · subst j
      by_cases gb : g ∈ B
      · exact ⟨i,by rwa [zi]⟩
      exact ⟨e,by rw [ze];exact mem_union_left _ (mem_sdiff.mpr ⟨gj,gb⟩)⟩
    by_cases ji : j = i
    · subst j
      exact ⟨e,by rw [ze];exact mem_union_right _ gj⟩
    exact ⟨j,by rwa [same _ je ji]⟩
  have gain : gains u e X Z := by
    refine ⟨?_,i,ie,inc⟩
    intro j je
    by_cases ji : j = i
    · subst j;exact inc.le
    rw [same j je ji]
    rcases st.2.2 _ je ji with eq|better
    · rw [eq]
    exact better.1.le
  refine opt.2.2 Z ⟨all,?_,?_⟩ ?_ gain
  · intro j je
    by_cases ji : j = i
    · subst j
      by_contra no
      rw [not_nonempty_iff_eq_empty.mp no] at inc
      exact not_lt_of_ge (monotone hu i (empty_subset (X i))) inc
    rw [same _ je ji]
    exact st.1.2.1 j je
  · intro a ae b be g gb
    by_cases ai : a = i
    · subst a
      by_cases bi : b = i
      · subst b
        exact monotone hu i (erase_subset g (Z i))
      refine le_trans ?_ inc.le
      rw [same _ be bi] at gb ⊢
      rcases st.2.2 _ be bi with eq|better
      · rw [eq] at gb ⊢
        exact opt.1.2.2 i ie b be g gb
      exact (monotone hu i (erase_subset _ _)).trans better.2.2.2
    rw [same _ ae ai]
    by_cases bi : b = i
    · subst b
      rw [zi] at gb ⊢
      exact cl a ae g gb
    rw [same _ be bi] at gb ⊢
    exact st.1.2.2 a ae b be g gb
  intro b be g gb
  refine le_trans ?_ (monotone hu e returns)
  by_cases bi : b = i
  · subst b
    rw [zi]
    exact (monotone hu e ((erase_subset _ _).trans sub)).trans (low_cost hu ce low).le
  rw [same _ be bi] at gb ⊢
  rcases st.2.2 _ be bi with eq|better
  · rw [eq] at gb ⊢
    exact ce b be g gb
  exact (monotone hu e (erase_subset _ _)).trans (low_cost hu ce better.2.2.1).le
end EfxRelease

open Finset EfxTwin EfxRelease
namespace EfxRelease
variable {n m : ℕ} {u : Row n m} {e i : Fin n} {X Y : Table n m} {A B D : Bag m}

lemma moves (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (ce : cap u e X e D) (win : val u i (X i) < val u i D)
    (st : live u e i X D Y) (fail : ¬ stalled u e i X Y) :
    ∃ Z, live u e i X D Z ∧ gains u e Y Z ∧
      ∃ j, j ≠ e ∧ j ≠ i ∧ ¬high u e X D (X j) ∧ val u j (X j) < val u j (Y e) := by
  classical
  let W (S : Bag m) := ∃ a, a ≠ e ∧ rate u i X Y a < val u a S
  have hw : W (Y e) := by
    unfold stalled at fail
    push Not at fail
    exact fail
  let L := (Y e).powerset.filter W
  obtain ⟨C,cm,mi⟩ := L.exists_min_image card
    ⟨Y e,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hw⟩⟩
  obtain ⟨sb,j,je,gt⟩ := mem_filter.mp cm
  have sub := mem_powerset.mp sb
  have cl : clear u e Y C := by
    intro a ae g gc
    have sm : val u a (C.erase g) ≤ rate u i X Y a := by
      by_contra! ag
      exact (card_erase_lt_of_mem gc).not_ge (mi _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset g C).trans sub),a,ae,ag⟩))
    by_cases ai : a = i
    · subst a
      rw [rate,if_pos rfl] at sm
      exact sm.trans (by rw [show Y i = D from st.2.1];exact win.le)
    rwa [rate, if_neg ai] at sm
  have low := frozen hu opt ie win st
  have capi : val u i C ≤ val u i (X i) :=
    le_of_not_gt (takeBack hu opt ie ce st low sub cl)
  have ji : j ≠ i := by
    intro h; subst j
    rw [rate,if_pos rfl] at gt
    exact capi.not_gt gt
  rw [rate,if_neg ji] at gt
  obtain ⟨Z,oz,gz,zj,ze,same,_⟩ := releaseTake st.1 hu sub cl je gt
  have zi : Z i = D := (same i ie ji.symm).trans st.2.1
  have up : val u j (X j) < val u j (Z j) := by
    rw [zj]
    rcases st.2.2 _ je ji with h|h
    · rwa [h] at gt
    exact h.1.trans gt
  have cz : ¬high u e X D (Z j) := by
    rw [zj]
    exact fun h => low (high_raise h (monotone hu e sub))
  have vacant : ¬high u e X D (Z e) := by
    refine frozen_aux hu opt ie win ⟨oz,zi,?_⟩
    intro a ae ai
    by_cases aj : a = j
    · subst a; exact .inr ⟨up,cz⟩
    rw [same a ae aj]
    exact (st.2.2 _ ae ai).imp_right fun h => ⟨h.1,h.2.2.1⟩
  have startlow : ¬high u e X D (X j) := by
    rcases st.2.2 _ je ji with h | h
    · rw [ze,h] at vacant
      exact fun hi => vacant (high_raise hi (monotone hu e subset_union_right))
    exact h.2.1
  refine ⟨Z,⟨oz,zi,?_⟩,gz,j,je,ji,startlow,up.trans_le ?_⟩
  intro a ae ai
  by_cases aj : a = j
  · subst a; exact .inr ⟨up,startlow,cz,by rwa [zj]⟩
  rw [same a ae aj]
  exact st.2.2 _ ae ai
  rw [zj];exact monotone hu j sub
end EfxRelease

theorem efx_release_terminal {n m : ℕ} {u : EfxRelease.Row n m} {e i : Fin n}
    {X : EfxRelease.Table n m} {D : Bag m}
    (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (sub : D ⊆ X e) (cl : clear u e X D) (ce : cap u e X e D)
    (win : val u i (X i) < val u i D) :
    ∃ Y, live u e i X D Y ∧ stalled u e i X Y ∧ ¬high u e X D (Y e) := by
  classical
  obtain ⟨Z,sz⟩ := (seed hu opt ie sub cl win).2
  let F := univ.filter (live u e i X D)
  let W := (univ : Finset (Fin n)).erase e
  obtain ⟨Y,hy,top⟩ := F.exists_max_image (fun T => ∑ j ∈ W, val u j (T j))
    ⟨Z,mem_filter.mpr ⟨mem_univ _,sz⟩⟩
  have st := (mem_filter.mp hy).2
  refine ⟨Y,st,?_,frozen hu opt ie win st⟩
  by_contra fail
  obtain ⟨A,sa,⟨le,j,je,lt⟩,_⟩ := moves hu opt ie ce win st fail
  apply not_lt_of_ge (top A (mem_filter.mpr ⟨mem_univ _,sa⟩))
  exact sum_lt_sum (fun k hk => le k (mem_erase.mp hk).1)
    ⟨j,mem_erase.mpr ⟨je,mem_univ _⟩,lt⟩
