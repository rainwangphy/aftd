import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_reach_permute_new

Topic: fair_division   Node: 40dbd4e967c8

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

Fix a reachable group in an old table. In a new table suppose all regular rows can sit at their own slots, the insider slots off e are unchanged, all outsider slots are rejected at the old insider thresholds and the vacancy is accepted by an insider. A permutation then serves everyone in the new table. Values are nonnegative.
-/

open Finset EfxReach EfxSparePath

theorem efx_reach_permute_new {n m : ℕ}
    (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hu : ∀ i g, 0 ≤ u i g) (Y : EfxReach.Table n m)
    (diag : ∀ i, i ≠ e → efx_slot_accepts u f Y Finset.univ i (Y i))
    (same : ∀ i ∈ EfxReach.group u f X e, i ≠ e → Y i = X i)
    (reject : ∀ i, i ∉ EfxReach.group u f X e → ¬ EfxSparePath.accepts u f X e (Y i))
    (acc : EfxSparePath.accepts u f X e (Y e)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, efx_slot_accepts u f Y Finset.univ i (Y (p i)) := by
  classical
  let S := group u f X e
  let R := fun i j => efx_slot_accepts u f Y univ i (Y j)
  apply finite_assignment_closed_vacancy R e diag
  intro B he hc
  by_contra! no
  have step (i) (hi : i ∈ B ∩ S) (V) (ha : atOld u f X e i V) :
      efx_slot_accepts u f Y univ i V := by
    have lift (T) (ht : additive_valuation (u i) V ≤ additive_valuation (u i) T)
        (ht' : additive_valuation (u i) (Y e) ≤ additive_valuation (u i) T) :
        efx_slot_accepts u f Y univ i T := by
      refine ⟨ha.1.trans ht,fun j _ g hg => ?_⟩
      by_cases hj : j = e
      · subst j
        rw [additive_valuation_erase_of_mem _ _ _ hg]
        exact (sub_le_self _ (hu i g)).trans ht'
      by_cases sj : j ∈ S
      · rw [same j sj hj] at hg ⊢
        exact (ha.2 j (mem_erase.mpr ⟨hj,mem_univ _⟩) g hg).trans ht
      rw [additive_valuation_erase_of_mem _ _ _ hg]
      apply (sub_le_self _ (hu i g)).trans
      by_contra! lt
      have le := ht.trans lt.le
      exact reject j sj ⟨i,(mem_inter.mp hi).2,ha.1.trans le,
        fun k hk x h => (ha.2 k hk x h).trans le⟩
    rcases le_total (additive_valuation (u i) (Y e)) (additive_valuation (u i) V) with le|le
    · exact lift _ le_rfl le
    exact (no i (mem_inter.mp hi).1 (lift _ le le_rfl)).elim
  have hs : closed u f X e (B ∩ S) := by
    intro i hi j ne h
    have sj := stable u f X e _ (mem_inter.mp hi).2 j ne h
    refine mem_inter.mpr ⟨hc i (mem_inter.mp hi).1 j ne ?_,sj⟩
    unfold R
    rw [same j sj ne]
    exact step i hi _ h
  obtain ⟨a,ha,h⟩ := acc
  have hB : a ∈ B ∩ S := (mem_filter.mp ha).2 (B ∩ S)
    (mem_inter.mpr ⟨he,inside u f X e⟩) hs
  exact no a (mem_inter.mp hB).1 (step a hB _ h)
