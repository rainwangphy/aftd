import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_reach_leave_insider

Topic: fair_division   Node: f0ca83fb866d

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N29 of the conditions graph, from the fixed reachable group and the free-pair improvement argument in derivations.md.

In a legal table, every member b of the group reachable from e can be left out. There is a permutation sending b to slot e, fixing outsiders and serving all other insiders on accepted old regular slots.
-/

open Finset EfxReach EfxSparePath

theorem efx_reach_leave_insider {n m : ℕ}
    (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (b : Fin n) (hb : b ∈ EfxReach.group u f X e) :
    ∃ p : Equiv.Perm (Fin n), p b = e ∧ (∀ i, i ∉ EfxReach.group u f X e → p i = i) ∧
      ∀ i ∈ EfxReach.group u f X e, i ≠ b →
        efx_slot_accepts u f X (Finset.univ.erase e) i (X (p i)) := by
  classical
  let S := group u f X e
  let R := fun i j => (j = e → i = b) ∧ (i ∉ S → j = i) ∧
    (j ≠ e → atOld u f X e i (X j))
  have diag (i : Fin n) (ne : i ≠ e) : R i i := by
    exact ⟨fun h => (ne h).elim,fun _ => rfl,fun _ => restrict u f X e (hx.2.1 i ne)⟩
  have hall : ∃ p : Equiv.Perm (Fin n), ∀ i, R i (p i) := by
    apply finite_assignment_closed_vacancy R e diag
    intro B he hc
    have hs : closed u f X e (B ∩ S) := by
      intro i hi j ne h
      obtain ⟨hiB,hiS⟩ := mem_inter.mp hi
      have r : R i j := ⟨fun h' => (ne h').elim,fun no => (no hiS).elim,fun _ => h⟩
      exact mem_inter.mpr ⟨hc i hiB j ne r,stable u f X e i hiS j ne h⟩
    have hB : b ∈ B ∩ S := (mem_filter.mp hb).2 (B ∩ S)
      (mem_inter.mpr ⟨he,inside u f X e⟩) hs
    exact ⟨b,(mem_inter.mp hB).1,fun _ => rfl,fun no => (no hb).elim,fun ne => (ne rfl).elim⟩
  obtain ⟨p,hp⟩ := hall
  obtain ⟨c,hc⟩ := p.surjective e
  have cb : c = b := (hp c).1 hc
  refine ⟨p,cb ▸ hc,fun i => (hp i).2.1,?_⟩
  intro i _ ne
  exact (hp i).2.2 (fun h => ne ((hp i).1 h))
