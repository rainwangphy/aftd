import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEntryCeiling
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_entry_welfare

Topic: fair_division   Node: f918dd7f8ff0

Provenance: helper lemma. OP-7, IN-4063. Experiments 103781 and 103789, refined in 103857 and 103859. Compare efx_envy_free_exact_half_loss and arXiv:1902.04319 §3 on key goods, arXiv:2302.09633 and arXiv:2601.12849 on welfare, AAMAS 2023 p2688 on resilience. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For EfxEntry.u e r t with e and r distinct and positive natural t, the table before e r assigns all goods disjointly, with e empty. All rows except e weakly prefer their own bundles to every bundle. Each member of group e r receives price n t plus ten times bonus n t. The total utility of rows other than e is at least their total utility in any disjoint partial assignment. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w = EfxEntry.u e r t write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument.
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxBarrier EfxEntry
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r i j : Fin n}

lemma legacy_location (ne : e ≠ r) (a i : Fin n) :
    (high a ∈ before e r i ↔ i = if a = e then r else a) ∧
    (low a ∈ before e r i ↔ i = if a = e then r else a) := by
  by_cases ae : a = e
  · subst a
    by_cases ie : i = e
    · subst i
      simp [before,ne]
    by_cases ir : i = r
    · subst i
      simp [before,ne.symm]
    simp [before,ie,ir,(Ne.symm ie)]
  by_cases ie : i = e
  · subst i
    simp [before,ae,(Ne.symm ae)]
  by_cases ir : i = r
  · subst i
    simp [before,ne,ne.symm,ae,(Ne.symm ae),eq_comm]
  simp [before,ie,(Ne.symm ie),ir,(Ne.symm ir),ae,(Ne.symm ae),eq_comm]

lemma legacy_cover (ne : e ≠ r) : EfxRelease.allGoods (before e r) := by
  constructor
  · intro i j ij
    apply disjoint_left.mpr
    intro g gi gj
    rcases cases_good g with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact ij (((legacy_location ne a i).1.mp gi).trans ((legacy_location ne a j).1.mp gj).symm)
    · exact ij (((legacy_location ne a i).2.mp gi).trans ((legacy_location ne a j).2.mp gj).symm)
  · intro g
    rcases cases_good g with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · exact ⟨_, (legacy_location ne a _).1.mpr rfl⟩
    · exact ⟨_, (legacy_location ne a _).2.mpr rfl⟩

lemma legacy_item (ne : e ≠ r) (ht : 1 ≤ t) (ie : i ≠ e)
    {g : Good n} (gj : g ∈ before e r j) : u e r t i g ≤ u e r t j g := by
  have hs := scale_ge n
  have hb := bonus_ge n ht
  have hp := price_eq n t
  by_cases ij : i = j
  · subst i
    exact le_rfl
  by_cases je : j = e
  · subst j
    simp [before] at gj
  by_cases jr : j = r
  · subst j
    simp only [before,if_neg ne.symm,if_true,if_false,if_pos rfl,mem_insert,mem_singleton] at gj
    rcases gj with rfl | rfl | rfl | rfl <;>
      simp [u,ne,ne.symm,ie,(Ne.symm ie),ij,(Ne.symm ij)] <;> linarith
  simp only [before,if_neg je,if_neg jr,mem_insert,mem_singleton] at gj
  by_cases ir : i = r
  · subst i
    rcases gj with rfl | rfl <;>
      simp [u,ne.symm,je,(Ne.symm je),jr,(Ne.symm jr)] <;> linarith
  rcases gj with rfl | rfl <;>
    simp [u,ie,ir,je,jr,ij,(Ne.symm ij)] <;> linarith

lemma legacy_group_pay (hi : i ∈ group e r) :
    EfxTwin.V (u e r t i) (before e r i) = price n t + 10 * bonus n t := by
  obtain ⟨ie,ir⟩ := group_iff.mp hi
  simp [EfxTwin.V,additive_valuation,sum_insert,before,u,ie,ir]

lemma legacy_r_pay (ne : e ≠ r) :
    EfxTwin.V (u e r t r) (before e r r) = 8 * bonus n t - scale n + 1 := by
  simp [EfxTwin.V,additive_valuation,sum_insert,before,u,ne,ne.symm] <;> ring

lemma legacy_free (ne : e ≠ r) (ht : 1 ≤ t) (ie : i ≠ e) (j : Fin n) :
    EfxTwin.V (u e r t i) (before e r j) ≤ EfxTwin.V (u e r t i) (before e r i) := by
  have hn : 1 ≤ (n : ℝ) := by
    have he := e.isLt
    exact_mod_cast (show 1 ≤ n by omega)
  have hs : 3 ≤ scale n := by unfold scale; linarith
  have hb := bonus_ge n ht
  have hp := price_eq n t
  by_cases ij : i = j
  · subst j
    exact le_rfl
  by_cases ir : i = r
  · subst i
    rw [legacy_r_pay ne]
    by_cases je : j = e
    · subst j
      simp [EfxTwin.V,additive_valuation,before] <;> linarith
    simp [EfxTwin.V,additive_valuation,sum_insert,before,u,ne.symm,je,(Ne.symm ij)] <;> linarith
  rw [legacy_group_pay (group_iff.mpr ⟨ie,ir⟩)]
  by_cases je : j = e
  · subst j
    simp [EfxTwin.V,additive_valuation,before] <;> linarith
  by_cases jr : j = r
  · subst j
    simp [EfxTwin.V,additive_valuation,sum_insert,before,u,ne,ne.symm,ie,(Ne.symm ie),ir,(Ne.symm ir)] <;> linarith
  simp [EfxTwin.V,additive_valuation,sum_insert,before,u,ie,ir,je,jr,(Ne.symm ij)] <;> linarith

lemma legacy (ne : e ≠ r) (ht : 1 ≤ t) :
    EfxRelease.allGoods (before e r) ∧ before e r e = ∅ ∧
    (∀ i, i ≠ e → ∀ j, EfxTwin.V (u e r t i) (before e r j) ≤ EfxTwin.V (u e r t i) (before e r i)) ∧
    (∀ i ∈ group e r, EfxTwin.V (u e r t i) (before e r i) = price n t + 10 * bonus n t) ∧
    ∀ Y : Fin n → EfxBarrier.Seat n, is_partial_allocation Y →
      (∑ i ∈ univ.erase e, EfxTwin.V (u e r t i) (Y i)) ≤
        ∑ i ∈ univ.erase e, EfxTwin.V (u e r t i) (before e r i) := by
  have hc := legacy_cover ne
  refine ⟨hc, by simp [before], fun _ ie => legacy_free ne ht ie,
    fun _ hi => legacy_group_pay hi, ?_⟩
  intro Y hd
  choose f hf using hc.2
  let w : Good n → ℝ := fun g => u e r t (f g) g
  have own (i : Fin n) (g : Good n) (hg : g ∈ before e r i) : w g = u e r t i g := by
    have eq : f g = i := by
      by_contra h
      exact disjoint_left.mp (hc.1 _ _ h) (hf g) hg
    simp [w,eq]
  let A := (univ : Finset (Fin n)).erase e
  have cover : A.biUnion (before e r) = univ := by
    ext g
    obtain ⟨j,hj⟩ := hc.2 g
    have je : j ≠ e := by
      rintro rfl
      simp [before] at hj
    exact iff_of_true (mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨je,mem_univ _⟩,hj⟩) (mem_univ _)
  unfold EfxTwin.V additive_valuation
  calc
    _ ≤ ∑ i ∈ A, ∑ g ∈ Y i, w g :=
      sum_le_sum fun i hi => sum_le_sum fun g _ => legacy_item ne ht (mem_erase.mp hi).1 (hf g)
    _ = ∑ g ∈ A.biUnion Y, w g :=
      (sum_biUnion (f := w) (fun a _ b _ ab => hd a b ab)).symm
    _ ≤ ∑ g : Good n, w g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (positive e r ht (f g) g).le)
    _ = ∑ g ∈ A.biUnion (before e r), w g := by rw [cover]
    _ = ∑ i ∈ A, ∑ g ∈ before e r i, w g :=
      sum_biUnion (f := w) (fun a _ b _ ab => hc.1 a b ab)
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun g hg => own i g hg
end EfxEntry

open Finset EfxTwin EfxBarrier EfxEntry

theorem efx_entry_welfare {n t : ℕ} {e r : Fin n} (ne : e ≠ r) (ht : 1 ≤ t) :
    EfxRelease.allGoods (before e r) ∧ before e r e = ∅ ∧
    (∀ i, i ≠ e → ∀ j, EfxTwin.V (EfxEntry.u e r t i) (before e r j) ≤ EfxTwin.V (EfxEntry.u e r t i) (before e r i)) ∧
    (∀ i ∈ group e r, EfxTwin.V (EfxEntry.u e r t i) (before e r i) = price n t + 10 * bonus n t) ∧
    ∀ Y : Fin n → Seat n, is_partial_allocation Y →
      (∑ i ∈ univ.erase e, EfxTwin.V (EfxEntry.u e r t i) (Y i)) ≤
        ∑ i ∈ univ.erase e, EfxTwin.V (EfxEntry.u e r t i) (before e r i) := by
  exact legacy ne ht
