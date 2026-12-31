import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NotEfxTerminalTwoWinnerReserve
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts

/-!
# efx_priority_two_spares_forced

Topic: fair_division   Node: cbf8ba40f137

Provenance: helper lemma. IN-3703. Consequence of the line 2 counterexample for efx_additive_exists_of_five_le, OP-7, arXiv:2208.08782 §4.1 question 2. Limit on strengthening efx_priority_three_less with a prescribed priority agent. See the comparison with arXiv:2102.10654 §4 in line2.md.

There are six agents with strictly positive additive values on fourteen goods and a partial EFX allocation with two unused goods and no envy of the unused pool. A designated agent gets 200, but in every different partial EFX allocation she gets at most 112. In particular any partial EFX allocation with at most one unused good must give up her maximum. A complete EFX allocation exists for the same values.
-/

namespace TwoReserve
open Finset
lemma pass_old : EfxPriorityPool.pass u old :=
  ⟨legal.1, fun i j => (diag i).2 j (mem_univ _)⟩

lemma below (Y : T) (h : EfxPriorityPool.pass u Y) (diff : Y ≠ old) :
    val 5 (Y 5) ≤ 112 := by
  by_contra high
  have keep : old 5 ⊆ Y 5 := by
    intro g hg
    by_contra miss
    have small : ∀ x ∈ old 5, val 5 (univ.erase x) ≤ 112 := by decide
    apply high
    refine le_trans ?_ (small g hg)
    exact sum_le_sum_of_subset fun a ha => mem_erase.mpr ⟨fun e => miss (e ▸ ha), mem_univ _⟩
  have ok (i : I) : efx_slot_accepts u (fun _ => 0) Y univ i (Y i) :=
    ⟨sum_nonneg fun x _ => (pos i x).le, fun j _ => h.2 i j⟩
  exact diff (unique _ (full Y h.1 keep (Equiv.refl I) ok))

def allGoods : G → I := ![1,0,1,1,2,2,2,3,3,1,1,4,0,5]
lemma complete : is_efx_goods u allGoods := by
  have chk : ∀ i j : I, ∀ x ∈ bundle_of allGoods j,
      val i ((bundle_of allGoods j).erase x) ≤ val i (bundle_of allGoods i) := by decide
  intro i j _ x hx
  exact (leval _ _ _).mpr (chk i j x hx)
end TwoReserve

theorem efx_priority_two_spares_forced :
    ∃ (u : Fin 6 → Fin 14 → ℝ) (X : EfxReach.Table 6 14) (v : Fin 6),
      (∀ i g, 0 < u i g) ∧ EfxPriorityPool.pass u X ∧
      (EfxReach.spare X).card = 2 ∧
      (∀ i, additive_valuation (u i) (EfxReach.spare X) ≤ additive_valuation (u i) (X i)) ∧
      additive_valuation (u v) (X v) = 200 ∧
      (∀ Y, EfxPriorityPool.pass u Y → Y ≠ X → additive_valuation (u v) (Y v) ≤ 112) ∧
      ∃ σ : Fin 14 → Fin 6, is_efx_goods u σ := by
  refine ⟨TwoReserve.u, TwoReserve.old, 5, TwoReserve.pos, TwoReserve.pass_old, by decide,
    ?_, ?_, ?_, TwoReserve.allGoods, TwoReserve.complete⟩
  · have chk : ∀ i, TwoReserve.val i (EfxReach.spare TwoReserve.old) ≤
        TwoReserve.val i (TwoReserve.old i) := by decide
    exact fun i => (TwoReserve.leval _ _ _).mpr (chk i)
  · have chk : TwoReserve.val 5 (TwoReserve.old 5) = 200 := by decide
    unfold TwoReserve.val at chk
    unfold additive_valuation TwoReserve.u
    rw [← Nat.cast_sum]
    exact_mod_cast chk
  · intro Y h d
    have chk := TwoReserve.below Y h d
    unfold TwoReserve.val at chk
    unfold additive_valuation TwoReserve.u
    rw [← Nat.cast_sum]
    exact_mod_cast chk
