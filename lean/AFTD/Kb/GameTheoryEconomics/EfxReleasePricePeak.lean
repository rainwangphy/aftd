import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_price_peak

Topic: fair_division   Node: a8038aeff101

Provenance: helper lemma. OP-7, IN-4063. Experiments 103723, 103767, 103769, 103801. Compare efx_partial_replacement_barrier and efx_terminal_pair_options. Reuses the minimal wanted subset idea from arXiv:1907.04596 §2. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use EfxRelease with strictly positive real additive values u. A price peak X for omission e maximizes the occupied payments in the Pareto order among disjoint partitions with nonempty mutually EFX occupied bundles and enough value in the free pile X e for e to cover their single deletions. For any m ≥ n and e in Fin n such an X exists. At every price peak X let D be any subset of X e whose deletions every occupied agent covers. For each occupied agent i who strictly prefers D to her seat, her old seat together with the residual X e minus D fails to pay in row e for some occupied deletion or some deletion of D.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxRelease
namespace EfxRelease

variable {n m : ℕ}
def peak (u : Row n m) (e : Fin n) (X : Table n m) :=
  occupied u e X ∧ cap u e X e (X e) ∧
    ∀ Y, occupied u e Y → cap u e Y e (Y e) → gains u e X Y → False

def high (u : Row n m) (e : Fin n) (X : Table n m) (D W : Bag m) :=
  cap u e X e W ∧ Pass (u e) W D

def live (u : Row n m) (e i : Fin n) (X : Table n m) (D : Bag m) (Y : Table n m) :=
  occupied u e Y ∧ Y i = D ∧
    ∀ j, j ≠ e → j ≠ i → Y j = X j ∨
      (val u j (X j) < val u j (Y j) ∧
       ¬high u e X D (X j) ∧ ¬high u e X D (Y j) ∧ val u i (Y j) ≤ val u i (X i))

def rate (u : Row n m) (i : Fin n) (X Y : Table n m) (j : Fin n) :=
  if j = i then val u i (X i) else val u j (Y j)

def stalled (u : Row n m) (e i : Fin n) (X Y : Table n m) :=
  ∀ j, j ≠ e → val u j (Y e) ≤ rate u i X Y j
end EfxRelease

namespace EfxRelease
variable {n m : ℕ} {u : Row n m} {e i : Fin n} {X Y : Table n m} {A B D : Bag m}
lemma high_raise (h : high u e X D A) (ge : val u e A ≤ val u e B) :
    high u e X D B :=
  ⟨fun j je g hg => (show val u e ((X j).erase g) ≤ val u e A from h.1 j je g hg).trans ge,
   fun g hg => (show val u e (D.erase g) ≤ val u e A from h.2 g hg).trans ge⟩

lemma low_cost (hu : ∀ j g, 0 < u j g) (ce : cap u e X e D) (bad : ¬high u e X D A) :
    val u e A < val u e D :=
  lt_of_not_ge fun ge =>
    bad (high_raise (A:=D) ⟨ce,fun g _ => monotone hu e (erase_subset _ _)⟩ ge)

lemma frozen_aux (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (win : val u i (X i) < val u i D) (st : occupied u e Y ∧ Y i = D ∧ ∀ j, j ≠ e → j ≠ i → Y j = X j ∨ (val u j (X j) < val u j (Y j) ∧ ¬high u e X D (Y j))) :
    ¬high u e X D (Y e) := by
  intro hy
  have inc : gains u e X Y := by
    refine ⟨?_,i,ie,by rw [st.2.1]; exact win⟩
    intro j je
    by_cases ji : j = i
    · subst j; rw [st.2.1]; exact win.le
    rcases st.2.2 _ je ji with h | h
    · rw [h]
    exact h.1.le
  refine opt.2.2 Y st.1 ?_ inc
  intro j je
  by_cases ji : j = i
  · subst j; rw [st.2.1]; exact hy.2
  rcases st.2.2 _ je ji with h | h
  · rw [h]; exact hy.1 j je
  have lt : val u e (Y j) < val u e (Y e) :=
    lt_of_not_ge fun ge => h.2 (high_raise hy ge)
  exact fun g _ => (monotone hu e (erase_subset g (Y j))).trans lt.le

lemma frozen (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (win : val u i (X i) < val u i D) (st : live u e i X D Y) :
    ¬high u e X D (Y e) := by
  refine frozen_aux hu opt ie win ⟨st.1,st.2.1,?_⟩
  intro j je ji
  exact (st.2.2 _ je ji).imp_right fun h => ⟨h.1,h.2.2.1⟩

lemma seed (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (sub : D ⊆ X e) (cl : clear u e X D) (win : val u i (X i) < val u i D) :
    ¬high u e X D ((X e \ D) ∪ X i) ∧ ∃ Y, live u e i X D Y := by
  obtain ⟨Y,oy,_,yi,ye,eq,_⟩ := releaseTake opt.1 hu sub cl ie win
  have st : live u e i X D Y := ⟨oy,yi,fun j je ji => Or.inl (eq j je ji)⟩
  exact ⟨by rw [←ye]; exact frozen hu opt ie win st,Y,st⟩
lemma hasPeak (hm : n ≤ m) (u : Row n m) (hu : ∀ i g, 0 < u i g) (e : Fin n) :
    ∃ X, peak u e X := by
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
  have sz : cap u e Z e (Z e) := by
    intro j je g gj
    rw [zi _ je] at gj ⊢
    rw [mem_singleton.mp gj,erase_singleton]
    exact monotone hu e (empty_subset (Z e))
  let family := univ.filter fun X : Table n m => occupied u e X ∧ cap u e X e (X e)
  obtain ⟨X,hx,top⟩ := family.exists_max_image (fun Y => ∑ i ∈ W, val u i (Y i))
    ⟨Z,mem_filter.mpr ⟨mem_univ _,occ,sz⟩⟩
  obtain ⟨ox,sx⟩ := (mem_filter.mp hx).2
  refine ⟨X,ox,sx,?_⟩
  intro Y oy sy gain
  obtain ⟨le,i,ie,lt⟩ := gain
  apply not_lt_of_ge (top Y (mem_filter.mpr ⟨mem_univ _,oy,sy⟩))
  exact sum_lt_sum (fun j hj => le j (mem_erase.mp hj).1)
    ⟨i,mem_erase.mpr ⟨ie,mem_univ _⟩,lt⟩
end EfxRelease

theorem efx_release_price_peak {n m : ℕ} (hm : n ≤ m) (u : EfxRelease.Row n m)
    (hu : ∀ j g, 0 < u j g) (e : Fin n) :
    (∃ X, peak u e X) ∧
    ∀ X, peak u e X → ∀ D ⊆ X e, clear u e X D →
      ∀ i, i ≠ e → val u i (X i) < val u i D →
        ¬high u e X D ((X e \ D) ∪ X i) := by
  exact ⟨hasPeak hm u hu e,fun _ opt _ sub cl _ ie win => (seed hu opt ie sub cl win).1⟩
