import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEntryWelfare
import AFTD.Kb.GameTheoryEconomics.EfxEntryCeiling
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_entry_simultaneous_loss

Topic: fair_division   Node: fcb89999b3ab

Provenance: helper lemma. OP-7, IN-4063. Experiments 103781 and 103789, refined in 103857 and 103859. Compare efx_envy_free_exact_half_loss and arXiv:1902.04319 §3 on key goods, arXiv:2302.09633 and arXiv:2601.12849 on welfare, AAMAS 2023 p2688 on resilience. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n and t, any two distinct agents e,r in Fin n and any t at least one, there exist a strictly positive real additive utility matrix w for n agents and n+n goods, two tables X,Z of bundles indexed by the agents, a set S of agents and a real number a, satisfying all of the following simultaneously. The set S excludes e and r and its cardinality plus two equals n. The scale a is strictly positive. X partitions all goods (EfxRelease.allGoods X) with X e empty. Every agent other than e values her own bundle in X at least as much as every bundle including e's. Among all disjoint partial assignments Y (is_partial_allocation Y), X maximizes the sum of utilities excluding e. Z also partitions all goods and is EFX on all n agents. For every i in S the old payment in X is exactly (20t+1)a and the new payment in Z is exactly (10t+1)a. Finally for every disjoint partial EFX assignment Y on all n agents, even allowing unassigned goods, every i in S receives at most (10t+1)a. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument. EFX on a table Y means ∀ i j, i ≠ j → EfxTwin.Pass (w i) (Y i) (Y j), also using the single valuation (w i).
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxBarrier EfxEntry
set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r : Fin n}

lemma after_owner (ne : e ≠ r) (g : Good n) :
    ∃ a, ∀ i, g ∈ after e r i ↔ i = a := by
  rcases cases_good g with ⟨j,rfl⟩|⟨j,rfl⟩
  · refine ⟨if j = e then r else j,?_⟩
    intro i
    by_cases je : j = e
    · subst j
      by_cases ie : i = e
      · subst i; simp [after,small,ne]
      by_cases ir : i = r
      · subst i; simp [after,ne.symm]
      simp [after,ie,ir,Ne.symm ie]
    by_cases ie : i = e
    · subst i; simp [after,small,je,Ne.symm je]
    by_cases ir : i = r
    · subst i
      simp only [after,if_neg ne.symm,if_pos rfl,if_neg je,mem_insert,
        mem_singleton,high_eq,je,false_or,if_true,if_false]
      exact eq_comm
    simp only [after,if_neg ie,if_neg ir,if_neg je,mem_singleton,high_eq]
    exact eq_comm
  refine ⟨e,?_⟩
  intro i
  by_cases ie : i = e
  · subst i
    simp only [after,if_pos rfl,iff_true]
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  by_cases ir : i = r
  · subst i; simp [after,ne.symm]
  simp [after,ie,ir]

lemma after_all (ne : e ≠ r) : EfxRelease.allGoods (after e r) := by
  constructor
  · intro i j ij
    refine disjoint_left.mpr ?_
    intro g gi gj
    obtain ⟨a,owner⟩ := after_owner ne g
    exact ij (((owner i).mp gi).trans ((owner j).mp gj).symm)
  intro g
  obtain ⟨a,owner⟩ := after_owner ne g
  exact ⟨a,(owner _).mpr rfl⟩

lemma after_key {i : Fin n} (ie : i ≠ e) (ir : i ≠ r) :
    EfxTwin.V (u e r t i) (after e r i) = price n t := by
  simp [after,ie,ir,EfxTwin.V,additive_valuation,u]

lemma after_small_le (v : Good n → ℝ) (a : Fin n)
    (rest : ∀ j, j ≠ a → v (low j) = 1) :
    EfxTwin.V v (small n) ≤ v (low a) + scale n := by
  have mem : low a ∈ small n := mem_image.mpr ⟨a,mem_univ _,rfl⟩
  have eq : (∑ g ∈ (small n).erase (low a), v g) =
      ∑ _g ∈ (small n).erase (low a), (1:ℝ) := by
    apply sum_congr rfl
    intro g hg
    obtain ⟨neq,gm⟩ := mem_erase.mp hg
    obtain ⟨j,_,rfl⟩ := mem_image.mp gm
    exact rest j (fun h => neq (congrArg low h))
  have le : (((small n).erase (low a)).card : ℝ) ≤ (n:ℝ) := by
    have bound := card_le_card (erase_subset (low a) (small n))
    rw [small_card] at bound
    exact_mod_cast bound
  unfold EfxTwin.V additive_valuation
  rw [← sum_erase_add _ _ mem,eq,sum_const,nsmul_eq_mul,mul_one]
  unfold scale
  linarith [Nat.cast_nonneg (α:=ℝ) n]

lemma after_small_paid (ne : e ≠ r) (ht : 1 ≤ t) {i : Fin n} (ie : i ≠ e) :
    EfxTwin.V (u e r t i) (small n) ≤ EfxTwin.V (u e r t i) (after e r i) := by
  by_cases ir : i = r
  · subst i
    have h := after_small_le (u e r t r) e (by
      intro j je
      simp [u,ne.symm,je])
    have own : EfxTwin.V (u e r t r) (after e r r) = 2 * bonus n t + (4 * bonus n t - scale n) := by
      simp [after,ne.symm,ne,EfxTwin.V,additive_valuation,u]
    have cost : u e r t r (low e) = 2 * bonus n t := by simp [u,ne.symm]
    rw [own]
    rw [cost] at h
    linarith [scale_ge n,bonus_ge n ht]
  have h := after_small_le (u e r t i) i (by
    intro j ji
    simp [u,ie,ir,ji])
  rw [after_key ie ir,price_eq]
  simpa [u,ie,ir] using h

lemma after_pair_paid (ne : e ≠ r) (ht : 1 ≤ t) {i : Fin n} (ir : i ≠ r) :
    u e r t i (high e) ≤ EfxTwin.V (u e r t i) (after e r i) ∧
    u e r t i (high r) ≤ EfxTwin.V (u e r t i) (after e r i) := by
  by_cases ie : i = e
  · subst i
    have mem : low e ∈ after e r e := by
      rw [after,if_pos rfl]
      exact mem_image.mpr ⟨e,mem_univ _,rfl⟩
    have h : EfxTwin.V (u e r t e) {low e} ≤ EfxTwin.V (u e r t e) (after e r e) :=
      EfxDeficit.rise (u:=u e r t) (fun a g => (positive e r ht a g).le) e
        (singleton_subset_iff.mpr mem)
    have cost : EfxTwin.V (u e r t e) {low e} = 4 * bonus n t := by
      simp [EfxTwin.V,additive_valuation,u]
    have a : u e r t e (high e) = 4 * bonus n t := by simp [u]
    have b : u e r t e (high r) = 1 := by simp [u,ne.symm]
    rw [cost] at h
    rw [a,b]
    exact ⟨h,by linarith [scale_ge n,bonus_ge n ht]⟩
  have a : u e r t i (high e) = 1 := by simp [u,ie,ir]
  have b : u e r t i (high r) = 1 := by simp [u,ie,ir]
  rw [after_key ie ir,a,b,price_eq]
  constructor <;> linarith [scale_ge n,bonus_ge n ht]

lemma recovery (ne : e ≠ r) (ht : 1 ≤ t) :
    EfxRelease.allGoods (after e r) ∧
    (∀ i j, i ≠ j → Pass (u e r t i) (after e r i) (after e r j)) ∧
    ∀ i ∈ group e r, EfxTwin.V (u e r t i) (after e r i) = price n t := by
  refine ⟨after_all ne,?_,fun i hi => after_key (group_iff.mp hi).1 (group_iff.mp hi).2⟩
  intro i j ij x hx
  have mono {A B : Seat n} (ab : A ⊆ B) : EfxTwin.V (u e r t i) A ≤ EfxTwin.V (u e r t i) B :=
    EfxDeficit.rise (u:=u e r t) (fun a g => (positive e r ht a g).le) i ab
  by_cases je : j = e
  · subst j
    rw [show after e r e = small n by simp [after]]
    exact (mono (erase_subset _ _)).trans (after_small_paid ne ht ij)
  by_cases jr : j = r
  · subst j
    have h := after_pair_paid ne ht ij
    have pair : after e r r = {high e,high r} := by simp [after,ne.symm]
    rw [pair] at hx ⊢
    rcases mem_insert.mp hx with eq|eq
    · rw [eq,erase_insert (by simp [ne])]
      simpa [EfxTwin.V,additive_valuation] using h.2
    rw [mem_singleton.mp eq,erase_insert_of_ne (high_inj.ne ne),erase_singleton]
    simpa [EfxTwin.V,additive_valuation] using h.1
  have single : after e r j = {high j} := by simp [after,je,jr]
  rw [single] at hx ⊢
  rw [mem_singleton.mp hx,erase_singleton]
  exact mono (empty_subset _)
end EfxEntry

open Finset EfxTwin EfxBarrier EfxEntry

theorem efx_entry_simultaneous_loss {n t : ℕ} {e r : Fin n} (ne : e ≠ r) (ht : 1 ≤ t) :
    ∃ (w : Fin n → Good n → ℝ) (X Z : Fin n → Seat n) (S : Finset (Fin n)) (a : ℝ),
      (∀ i g, 0 < w i g) ∧ S.card + 2 = n ∧ e ∉ S ∧ r ∉ S ∧ 0 < a ∧
      EfxRelease.allGoods X ∧ X e = ∅ ∧
      (∀ i, i ≠ e → ∀ j, EfxTwin.V (w i) (X j) ≤ EfxTwin.V (w i) (X i)) ∧
      (∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∑ i ∈ univ.erase e, EfxTwin.V (w i) (Y i)) ≤ ∑ i ∈ univ.erase e, EfxTwin.V (w i) (X i)) ∧
      EfxRelease.allGoods Z ∧ (∀ i j, i ≠ j → Pass (w i) (Z i) (Z j)) ∧
      (∀ i ∈ S, EfxTwin.V (w i) (X i) = (20 * (t:ℝ) + 1) * a ∧ EfxTwin.V (w i) (Z i) = (10*(t:ℝ)+1) * a) ∧
      ∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∀ i j, i ≠ j → Pass (w i) (Y i) (Y j)) →
          ∀ i ∈ S, EfxTwin.V (w i) (Y i) ≤ (10*(t:ℝ)+1) * a := by
  obtain ⟨pos,sz,bound⟩ := efx_entry_ceiling ne ht
  obtain ⟨all,empty,ef,gp,top⟩ := efx_entry_welfare ne ht
  obtain ⟨az,fair,pay⟩ := recovery ne ht
  refine ⟨EfxEntry.u e r t,before e r,after e r,group e r,scale n,pos,sz,
    by simp,by simp,by linarith [scale_ge n],all,empty,ef,top,az,fair,?_,bound⟩
  intro i hi
  exact ⟨by rw [gp i hi,price,bonus];ring,pay i hi⟩
