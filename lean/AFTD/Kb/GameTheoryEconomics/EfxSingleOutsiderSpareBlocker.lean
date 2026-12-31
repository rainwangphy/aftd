import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxInsiderPoolBound
import AFTD.Kb.GameTheoryEconomics.EfxZeroThresholdIff
import AFTD.Kb.GameTheoryEconomics.EfxRejectedPoolSum
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_single_outsider_spare_blocker

Topic: fair_division   Node: 776107b66a4d

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N30 of the conditions graph in derivations.md. Add the strict rejections from the same terminal partition.

With positive values and zero floors, at a legal best regular table with a sole outsider, each spare added to that outsider’s slot causes some insider to value a deletion strictly above her threshold. That insider rejects the old vacancy.
-/

open Finset EfxReach EfxTerminal

theorem efx_single_outsider_spare_blocker {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u (fun _ => 0) e X) (opt : EfxReach.best u (fun _ => 0) e X)
    (o : Fin n) (one : Finset.univ \ EfxReach.group u (fun _ => 0) X e = {o})
    (g : Fin m) (hg : g ∈ EfxReach.spare X) :
    ∃ i ∈ EfxReach.group u (fun _ => 0) X e, additive_valuation (u i) (X e) < EfxTerminal.threshold u X e i ∧
      ∃ d ∈ insert g (X o), EfxTerminal.threshold u X e i <
        additive_valuation (u i) ((insert g (X o)).erase d) := by
  classical
  let f : Fin n → ℝ := fun _ => 0
  let S := group u f X e
  have out : o ∉ S := by
    have mem : o ∈ univ \ S := by rw [show univ \ S = {o} from one]; simp
    exact (mem_sdiff.mp mem).2
  have rest (i : Fin n) (h : i ≠ o) : i ∈ S := by
    by_contra bad
    have mem : i ∈ univ \ S := mem_sdiff.mpr ⟨mem_univ _,bad⟩
    rw [show univ \ S = {o} from one] at mem
    exact h (mem_singleton.mp mem)
  have oe : o ≠ e := fun eq => out (eq.symm ▸ inside u f X e)
  let A := insert g (X o)
  have no : ¬ ∀ i ∈ S, ∀ d ∈ A, additive_valuation (u i) (A.erase d) ≤ threshold u X e i := by
    intro fine
    let Y := Function.update X o A
    have yo : Y o = A := Function.update_self _ _ _
    have same (i : Fin n) (ne : i ≠ o) : Y i = X i := Function.update_of_ne ne _ _
    have hd : is_partial_allocation Y := EfxReach.separate o X hx.1
      (insert_subset (mem_union_right _ hg) subset_union_left)
    have high : additive_valuation (u o) (X o) < additive_valuation (u o) (Y o) := by
      rw [yo]
      exact sum_lt_sum_of_subset (subset_insert _ _) (mem_insert_self _ _) ((mem_filter.mp hg).2 o)
        (hu o g) (fun x _ _ => (hu o x).le)
    have ok (i) (V) (acc : efx_slot_accepts u f X univ i V) :
        efx_slot_accepts u f Y univ i (if i = o then A else V) := by
      by_cases io : i = o
      · subst i
        rw [if_pos rfl]
        rw [yo] at high
        refine ⟨(hx.2.1 o oe).1.trans high.le,fun j _ d h => ?_⟩
        by_cases jo : j = o
        · subst j; rw [yo] at h ⊢
          rw [additive_valuation_erase_of_mem _ _ _ h]
          exact sub_le_self _ (hu o d).le
        rw [same j jo] at h ⊢
        exact ((hx.2.1 o oe).2 j (mem_univ _) d h).trans high.le
      rw [if_neg io]
      refine ⟨acc.1,fun j _ d h => ?_⟩
      by_cases jo : j = o
      · subst j; rw [yo] at h ⊢
        exact (fine i (rest i io) d h).trans
          ((efx_zero_threshold_iff u e X i V).mp (restrict u f X e acc))
      rw [same j jo] at h ⊢
      exact acc.2 j (mem_univ _) d h
    obtain ⟨p,perm,fix⟩ := EfxReach.fixed u f e X hx
    have legalY : legal u f e Y := by
      refine ⟨hd,fun i ne => ?_,p,fun i => ?_⟩
      · have v := ok i (X i) (hx.2.1 i ne)
        by_cases io : i = o
        · subst i;rw [yo];rw [if_pos rfl] at v;exact v
        rw [same i io];simpa only [if_neg io] using v
      have v := ok i _ (perm i)
      by_cases io : i = o
      · subst i;rw [fix o out,yo];rw [if_pos rfl] at v;exact v
      rw [same _ (fun eq => io (p.injective (eq.trans (fix o out).symm)))]
      simpa only [if_neg io] using v
    have ge (i) (_ : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
      by_cases io : i = o
      · subst i;exact high.le
      rw [same i io]
    exact not_lt_of_ge ((opt Y legalY ge).1 o oe) high
  push Not at no
  obtain ⟨i,hi,d,hd,gt⟩ := no
  refine ⟨i,hi,?_,d,hd,gt⟩
  have bound := (efx_insider_pool_bound u hu e X hx opt ⟨g,hg⟩ i hi).1
  rw [one,card_singleton,Nat.cast_one] at bound
  have sa : A ⊆ X o ∪ spare X := insert_subset (mem_union_right _ hg) subset_union_left
  have ss : X e ∪ A ⊆ pool S e X := by
    intro x h
    refine mem_filter.mpr ⟨mem_univ _,fun j hj je hxj => ?_⟩
    rcases mem_union.mp h with h|h
    · exact disjoint_left.mp (hx.1 j e je) hxj h
    rcases mem_union.mp (sa h) with h|h
    · exact disjoint_left.mp (hx.1 j o (by rintro rfl;exact out hj)) hxj h
    exact (mem_filter.mp h).2 j hxj
  have dis : Disjoint (X e) A := by
    apply disjoint_left.mpr
    intro x xe xa
    rcases mem_union.mp (sa xa) with h|h
    · exact disjoint_left.mp (hx.1 e o oe.symm) xe h
    exact (mem_filter.mp h).2 e xe
  have le : additive_valuation (u i) (X e) + additive_valuation (u i) A ≤
      additive_valuation (u i) (pool S e X) := by
    unfold additive_valuation
    rw [← sum_union dis]
    exact sum_le_sum_of_subset_of_nonneg ss fun x _ _ => (hu i x).le
  rw [additive_valuation_erase_of_mem _ _ _ hd] at gt
  change additive_valuation (u i) (pool S e X) < _ at bound
  linarith [hu i d]
