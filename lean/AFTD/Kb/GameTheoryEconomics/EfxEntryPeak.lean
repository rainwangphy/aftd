import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneDeletionInstability
import AFTD.Kb.GameTheoryEconomics.EfxEntryWelfare
import AFTD.Kb.GameTheoryEconomics.EfxEntryCeiling
import AFTD.Kb.GameTheoryEconomics.EfxReleasePricePeak
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_entry_peak

Topic: fair_division   Node: 1c83c549b85b

Provenance: helper lemma. OP-7, IN-4063. Experiments 103781 and 103789, refined in 103857 and 103859. Compare efx_envy_free_exact_half_loss and arXiv:1902.04319 §3 on key goods, arXiv:2302.09633 and arXiv:2601.12849 on welfare, AAMAS 2023 p2688 on resilience. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For every natural n at least 3, any two distinct agents e,r in Fin n and natural t at least 1, all four claims hold for the explicit profile EfxEntry.u e r t and table EfxEntry.start e r. First, this table is an EfxRelease.peak with e omitted, meaning Pareto maximal for the occupied payments subject to using all goods, nonempty mutually EFX occupied bundles and e covering each occupied deletion with her bundle. Second, every i in EfxEntry.group e r receives exactly EfxEntry.price n t plus ten times EfxEntry.bonus n t. Third, every agent i other than e values every singleton drawn from e's bundle at most as highly as her own bundle. Fourth, r strictly prefers the pair {EfxBarrier.high e, EfxBarrier.low e} to r's own bundle.
-/

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier EfxEntry

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier EfxEntry
namespace EfxEntry
variable {n t : ℕ} {e r : Fin n} {Y : Fin n → Seat n}
lemma restore_r (ne : e ≠ r) (ht : 1 ≤ t)
    (dis : is_partial_allocation Y)
    (paid : high e ∈ Y e ∧ low e ∈ Y e ∧ low r ∈ Y e)
    (improve : EfxRelease.gains (u e r t) e (start e r) Y) : False := by
  classical
  let Z := fun i => if i = e then ∅ else if i = r then Y r ∪ Y e else Y i
  have dz : is_partial_allocation Z := by
    intro i j ij
    by_cases ie : i = e
    · simp [Z,ie]
    by_cases je : j = e
    · simp [Z,je]
    simp only [Z,if_neg ie,if_neg je]
    by_cases ir : i = r
    · subst i
      rw [if_pos rfl,if_neg (Ne.symm ij)]
      exact disjoint_union_left.mpr ⟨dis r j ij,dis e j (Ne.symm je)⟩
    rw [if_neg ir]
    by_cases jr : j = r
    · subst j;rw [if_pos rfl]
      exact disjoint_union_right.mpr ⟨dis i r ij,dis i e ie⟩
    rw [if_neg jr]
    exact dis i j ij
  have slack (i) (ie : i ≠ e) :
      EfxTwin.V (u e r t i) (before e r i) - EfxTwin.V (u e r t i) (start e r i) ≤
      EfxTwin.V (u e r t i) (Z i) - EfxTwin.V (u e r t i) (Y i) := by
    by_cases ir : i = r
    · subst i
      rw [show Z r = Y r ∪ Y e by simp [Z,ne.symm]]
      have rel : EfxTwin.V (u e r t r) (Y r ∪ Y e) = EfxTwin.V (u e r t r) (Y r) + EfxTwin.V (u e r t r) (Y e) :=
        sum_union (dis _ _ ne.symm)
      have sub : ({high e,low e,low r} : Seat n) ⊆ Y e := by
        simpa only [insert_subset_iff,singleton_subset_iff] using paid
      have value : EfxTwin.V (u e r t r) {high e,low e,low r} = 4 * bonus n t + 1 := by
        simp [EfxTwin.V,additive_valuation,sum_insert,u,ne,ne.symm] <;> ring
      have ge := (sm (positive e r ht r)).monotone sub
      rw [value] at ge
      rw [rel,legacy_r_pay ne,(opening ne ht).2.2.2.1]
      linarith
    simp [before,start,Z,ie,ir]
  have top := (efx_entry_welfare ne ht).2.2.2.2 Z dz
  apply top.not_gt
  obtain ⟨weak,j,je,strict⟩ := improve
  refine sum_lt_sum ?_ ⟨j,mem_erase.mpr ⟨je,mem_univ _⟩,?_⟩
  · intro i hi
    have ie := (mem_erase.mp hi).1
    have le := weak i ie
    unfold EfxRelease.val at le
    linarith only [le,slack i ie]
  unfold EfxRelease.val at strict
  linarith only [strict,slack j je]
end EfxEntry

theorem efx_entry_peak {n t : ℕ} {e r : Fin n} (hn : 3 ≤ n) (ne : e ≠ r) (ht : 1 ≤ t) :
    EfxRelease.peak (EfxEntry.u e r t) e (start e r) ∧
    (∀ i ∈ group e r, EfxTwin.V (EfxEntry.u e r t i) (start e r i) = price n t + 10 * bonus n t) ∧
    (∀ i, i ≠ e → ∀ g ∈ start e r e,
      EfxTwin.V (EfxEntry.u e r t i) {g} ≤ EfxTwin.V (EfxEntry.u e r t i) (start e r i)) ∧
    EfxTwin.V (EfxEntry.u e r t r) (start e r r) < EfxTwin.V (EfxEntry.u e r t r) {high e, low e} := by
  obtain ⟨oc,ce,hpay,_,sing,excess⟩ := opening ne ht
  refine ⟨⟨oc,ce,?_⟩,hpay,sing,excess⟩
  intro Y oy cy inc
  have len := (efx_entry_ceiling ne ht).2.1
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (group e r).card by omega)
  have big (j) (hj : j ∈ group e r) :
      price n t < EfxTwin.V (EfxEntry.u e r t j) (Y j) := by
    have le := inc.1 j (group_iff.mp hj).1
    unfold EfxRelease.val at le
    rw [hpay j hj] at le
    linarith [scale_ge n,bonus_ge n ht]
  exact restore_r ne ht oy.1.1
    (demand ne ht oy.1.1 (fun j hj => (big j hj).le) hi (big i hi) (cy i (group_iff.mp hi).1)) inc
