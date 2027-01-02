import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxReleaseTerminal
import AFTD.Kb.GameTheoryEconomics.EfxReleasePricePeak
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_release_price_balance

Topic: fair_division   Node: abe6bfb8b67c

Provenance: helper lemma. OP-7, IN-4063. Experiments 103723, 103767, 103769, 103801. Compare efx_partial_replacement_barrier and efx_terminal_pair_options. Reuses the minimal wanted subset idea from arXiv:1907.04596 §2. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

Use EfxRelease with strictly positive real additive values u. A price peak X for omission e maximizes the occupied payments in the Pareto order among disjoint partitions with nonempty mutually EFX occupied bundles and enough value in the free pile X e for e to cover their single deletions. Suppose X is such a peak. Let D be a proper subset of X e. Each occupied row can pay for every deletion of D. Agent e can pay for every occupied deletion with D. Call a seat low if in row e it fails to pay for some deletion of an occupied seat or of D (negation of high u e X D). If an occupied row i strictly wants D, then some other low occupied row j strictly prefers the union of X i and the leftover X e minus D to X j. Also, there exists a nonempty set S of low occupied agents other than i for which the value to i of the leftover plus the sum of the values to i of their old seats is strictly below the sum of |S| copies of i's old payment.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxDeficit EfxRelease
open Finset EfxTwin EfxRelease
namespace EfxRelease

lemma stalled_small {n m : ℕ} {u : Row n m} {e i : Fin n} {X Y : Table n m}
    {D : Bag m} (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (ce : cap u e X e D) (cl : clear u e X D) (st : live u e i X D Y)
    (low : ¬high u e X D (Y e)) (endgame : stalled u e i X Y)
    (sub : D ⊂ X e) : val u i (Y e) < val u i (X i) := by
  classical
  by_contra! pay
  let p : Equiv.Perm (Fin n) := Equiv.swap e i
  have pe : Y (p e) = D := by simp [p,st.2.1]
  have pi' : Y (p i) = Y e := by simp [p]
  have rest (a : Fin n) (ae : a ≠ e) (ai : a ≠ i) : Y (p a) = Y a := by
    rw [show p a = a from Equiv.swap_apply_of_ne_of_ne ae ai]
  have covers (a b : Fin n) : Pass (u a) (Y (p a)) (Y b) := by
    by_cases ae : a = e
    · subst a
      rw [pe]
      by_cases be : b = e
      · subst b
        exact fun g _ => (monotone hu e (erase_subset g (Y e))).trans (low_cost hu ce low).le
      by_cases bi : b = i
      · subst b
        rw [st.2.1]
        exact fun g _ => monotone hu e (erase_subset g D)
      rcases st.2.2 b be bi with eq|changed
      · rw [eq]
        exact ce b be
      exact fun g _ => (monotone hu e (erase_subset g (Y b))).trans
        (low_cost hu ce changed.2.2.1).le
    by_cases ai : a = i
    · subst a
      rw [pi']
      by_cases be : b = e
      · subst b
        exact fun g _ => monotone hu i (erase_subset g (Y e))
      intro g gb
      refine le_trans ?_ pay
      by_cases bi : b = i
      · subst b
        rw [st.2.1] at gb ⊢
        exact cl i ie g gb
      rcases st.2.2 b be bi with eq|changed
      · rw [eq] at gb ⊢
        exact opt.1.2.2 i ie b be g gb
      exact (monotone hu i (erase_subset g (Y b))).trans changed.2.2.2
    rw [rest a ae ai]
    by_cases be : b = e
    · subst b
      have bound : val u a (Y e) ≤ val u a (Y a) := by
        simpa only [rate,if_neg ai] using endgame a ae
      exact fun g _ => (monotone hu a (erase_subset g (Y e))).trans bound
    exact st.1.2.2 a ae b be
  have hd : is_partial_allocation (fun a => Y (p a)) :=
    fun a b ab => st.1.1.1 _ _ (p.injective.ne ab)
  have span (g : Fin m) : ∃ a, g ∈ Y (p a) := by
    obtain ⟨b,gb⟩ := st.1.1.2 g
    obtain ⟨a,rfl⟩ := p.surjective b
    exact ⟨a,gb⟩
  let Z := fun a => Y (p a)
  have up (a) (ae : a ≠ e) : val u a (X a) ≤ val u a (Z a) := by
    unfold Z
    by_cases ai : a = i
    · subst a; rwa [pi']
    rw [rest a ae ai]
    rcases st.2.2 a ae ai with hh|hh
    · rw [hh]
    exact hh.1.le
  have nz (a) (ae : a ≠ e) : (Z a).Nonempty := by
    by_contra h
    have lo := up a ae
    rw [not_nonempty_iff_eq_empty.mp h] at lo
    exact lo.not_gt (EfxTwin.sm (hu a) (empty_ssubset.mpr (opt.1.2.1 a ae)))
  refine opt.2.2 Z ⟨⟨hd,span⟩,nz,fun a _ b _ => covers a (p b)⟩
    (fun b _ => covers e (p b)) ⟨up,?_⟩
  by_contra h
  have fixed (a) (ae : a ≠ e) (ai : a ≠ i) : Z a = X a := by
    show Y (p a) = X a
    rw [rest a ae ai]
    exact (st.2.2 a ae ai).resolve_right fun b =>
      h ⟨a,ae,by unfold Z; rw [rest a ae ai]; exact b.1⟩
  have free (g) (hg : g ∈ X i ∨ g ∈ X e) (ng : g ∉ D) : g ∈ Z i := by
    obtain ⟨a,ga⟩ := span g
    change g ∈ Z a at ga
    by_cases ae : a = e
    · subst a; unfold Z at ga; rw [pe] at ga; exact False.elim (ng ga)
    by_cases ai : a = i
    · rwa [← ai]
    rw [fixed a ae ai] at ga
    rcases hg with hi | he
    · exact False.elim (disjoint_left.mp (opt.1.1.1 a i ai) ga hi)
    exact False.elim (disjoint_left.mp (opt.1.1.1 a e ae) ga he)
  have grow : X i ⊂ Z i := by
    constructor
    · intro g hg
      exact free g (.inl hg) fun gd => disjoint_left.mp (opt.1.1.1 i e ie) hg (sub.1 gd)
    intro back
    apply sub.2
    intro g hg
    by_contra ng
    exact disjoint_left.mp (opt.1.1.1 i e ie) (back (free g (.inr hg) ng)) hg
  exact h ⟨i,ie,EfxTwin.sm (hu i) grow⟩

end EfxRelease
open Finset EfxTwin EfxRelease
namespace EfxRelease

lemma balance {n m : ℕ} {u : Row n m} {e i : Fin n} {X Y : Table n m} {D : Bag m}
    (hu : ∀ j g, 0 < u j g) (hx : occupied u e X) (ie : i ≠ e) (sub : D ⊂ X e)
    (liveY : live u e i X D Y) (small : val u i (Y e) < val u i (X i)) :
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (∀ j ∈ S, j ≠ e ∧ j ≠ i ∧ ¬ high u e X D (X j) ∧ val u j (X j) < val u j (Y j)) ∧
      val u i (X e \ D) + ∑ j ∈ S, val u i (X j) < ∑ _j ∈ S, val u i (X i) := by
  classical
  let R := ((univ : Finset (Fin n)).erase e).erase i
  let S := R.filter fun j => Y j ≠ X j
  have sr : S ⊆ R := filter_subset _ _
  have change (j) (hj : j ∈ S) :
      j ≠ e ∧ j ≠ i ∧ ¬ high u e X D (X j) ∧
      val u j (X j) < val u j (Y j) ∧ val u i (Y j) ≤ val u i (X i) := by
    obtain ⟨rj,ne⟩ := mem_filter.mp hj
    obtain ⟨ji,je'⟩ := mem_erase.mp rj
    have je := (mem_erase.mp je').1
    obtain ⟨win,low,_,le⟩ := (liveY.2.2 j je ji).resolve_left ne
    exact ⟨je,ji,low,win,le⟩
  have unchanged : (∑ j ∈ R \ S, val u i (X j)) = ∑ j ∈ R \ S, val u i (Y j) := by
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨rj,no⟩ := mem_sdiff.mp hj
    have eq : Y j = X j := by
      by_contra ne
      exact no (mem_filter.mpr ⟨rj,ne⟩)
    rw [eq]
  have total (Z : Table n m) (all : allGoods Z) :
      val u i (Z e) + (val u i (Z i) +
        ((∑ j ∈ R \ S, val u i (Z j)) + ∑ j ∈ S, val u i (Z j))) =
        val u i univ := by
    have cover : (univ : Finset (Fin n)).biUnion Z = univ := by
      apply eq_univ_of_forall
      intro g
      obtain ⟨j,hj⟩ := all.2 g
      exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
    have pw : ((univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint Z :=
      fun a _ b _ ne => all.1 a b ne
    have hi : i ∈ univ.erase e := mem_erase.mpr ⟨ie,mem_univ _⟩
    rw [sum_sdiff sr (f:=fun j => val u i (Z j))]
    unfold R
    rw [add_sum_erase _ (fun j => val u i (Z j)) hi,
      add_sum_erase _ (fun j => val u i (Z j)) (mem_univ e)]
    have sum := sum_biUnion (f:=u i) pw
    rw [cover] at sum
    exact sum.symm
  have eq := (total X hx.1).trans (total Y liveY.1.1).symm
  rw [unchanged,liveY.2.1] at eq
  have parts : val u i (X e \ D) + val u i D = val u i (X e) :=
    sum_sdiff sub.1 (f:=u i)
  have budget : (∑ j ∈ S, val u i (Y j)) ≤ ∑ _j ∈ S, val u i (X i) :=
    sum_le_sum fun j hj => (change j hj).2.2.2.2
  have lt : val u i (X e \ D) + ∑ j ∈ S, val u i (X j) < ∑ _j ∈ S, val u i (X i) := by
    linarith only [eq,parts,small,budget]
  refine ⟨S,?_,?_,lt⟩
  · by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty,sum_empty,add_zero] at lt
    apply lt.not_ge
    unfold val EfxTwin.V additive_valuation
    exact sum_nonneg fun g _ => (hu i g).le
  intro j hj
  obtain ⟨je,ji,low,win,_⟩ := change j hj
  exact ⟨je,ji,low,win⟩

end EfxRelease

open Finset EfxTwin EfxRelease

theorem efx_release_price_balance {n m : ℕ} {u : EfxRelease.Row n m} {e i : Fin n}
    {X : EfxRelease.Table n m} {D : Bag m}
    (hu : ∀ j g, 0 < u j g) (opt : peak u e X) (ie : i ≠ e)
    (sub : D ⊂ X e) (cl : clear u e X D) (ce : cap u e X e D)
    (win : val u i (X i) < val u i D) :
    (∃ j, j ≠ e ∧ j ≠ i ∧ ¬high u e X D (X j) ∧
      val u j (X j) < val u j ((X e \ D) ∪ X i)) ∧
    ∃ S : Finset (Fin n), S.Nonempty ∧
      (∀ j ∈ S, j ≠ e ∧ j ≠ i ∧ ¬high u e X D (X j)) ∧
      val u i (X e \ D) + ∑ j ∈ S, val u i (X j) < ∑ _j ∈ S, val u i (X i) := by
  constructor
  · obtain ⟨Y,oy,_,yi,ye,eq,_⟩ := releaseTake opt.1 hu sub.1 cl ie win
    have st : live u e i X D Y := ⟨oy,yi,fun j je ji => Or.inl (eq j je ji)⟩
    have fail : ¬stalled u e i X Y := by
      intro done
      have lt := stalled_small hu opt ie ce cl st (frozen hu opt ie win st) done sub
      rw [ye] at lt
      exact lt.not_ge (monotone hu i subset_union_right)
    obtain ⟨_,_,_,a⟩ := moves hu opt ie ce win st fail
    rwa [ye] at a
  obtain ⟨Y,st,done,low⟩ := efx_release_terminal hu opt ie sub.1 cl ce win
  have sm := stalled_small hu opt ie ce cl st low done sub
  obtain ⟨S,ne,mem,cost⟩ := balance hu opt.1 ie sub st sm
  exact ⟨S,ne,fun j hj => ⟨(mem j hj).1,(mem j hj).2.1,(mem j hj).2.2.1⟩,cost⟩
