import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEntrySimultaneousLoss
import AFTD.Kb.GameTheoryEconomics.EfxEntryWelfare
import AFTD.Kb.GameTheoryEconomics.EfxEntryCeiling
import AFTD.Kb.GameTheoryEconomics.EfxHallFinishMass
import AFTD.Kb.GameTheoryEconomics.EfxReleaseBasis
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.EfxHallPileStart
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_one_deletion_instability

Topic: fair_division   Node: 5c2f3a68baff

Provenance: original. Related work: OP-7, IN-4063. Experiments 103781 and 103789, refined in 103857 and 103859. Compare efx_envy_free_exact_half_loss and arXiv:1902.04319 §3 on key goods, arXiv:2302.09633 and arXiv:2601.12849 on welfare, AAMAS 2023 p2688 on resilience. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For every natural n at least 3, every natural t at least 1 and any two distinct agents e and r in Fin n, there exist a real additive profile w on Fin n by EfxBarrier.Good n (n+n goods), two tables X and Z each of type Fin n → EfxBarrier.Seat n, a good g, and a real scale a, satisfying the following conjunction. All entries of w are strictly positive and a is strictly positive. X partitions all goods (EfxRelease.allGoods X). The total utility in X is at least the total in every disjoint partial assignment Y (is_partial_allocation Y). The good g belongs to X e. Row r values X r at exactly (4t−1)a and X e with g removed at exactly 4ta. For all rows i,j and every x in X j, unless i=r, j=e and x=g simultaneously, row i values X j with x removed at most as highly as X i. Z partitions all goods and is EFX. For every i different from both e and r, agent i has value exactly (20t+1)a in X and exactly (10t+1)a in Z. Finally, for every disjoint partial EFX assignment Y, even allowing unassigned goods, every i different from both e and r has value at most (10t+1)a in Y. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument. EFX on a table Y means ∀ i j, i ≠ j → EfxTwin.Pass (w i) (Y i) (Y j), also using the single valuation (w i).
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxBarrier EfxEntry
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r : Fin n}

lemma opening_allGoods (ne : e ≠ r) : EfxRelease.allGoods (start e r) := by
  have hh (i j : Fin n) : high i ∈ start e r j ↔ i = j := by
    by_cases je : j = e
    · subst j
      simp [start]
    by_cases jr : j = r
    · subst j
      simp [start, ne.symm]
    simp [start, je, jr]
  have hl (i j : Fin n) : low i ∈ start e r j ↔ (if i = r then e else i) = j := by
    by_cases je : j = e
    · subst j
      by_cases ir : i = r <;> simp [start, ir]
    by_cases jr : j = r
    · subst j
      by_cases ir : i = r <;> simp [start, ne, ne.symm, ir]
    by_cases ir : i = r
    · subst i
      simp [start, je, jr, (Ne.symm je), (Ne.symm jr)]
    simp [start, je, jr, ir]
  constructor
  · intro j k jk
    apply disjoint_left.mpr
    intro g gj gk
    rcases cases_good g with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact jk (((hh i j).mp gj).symm.trans ((hh i k).mp gk))
    exact jk (((hl i j).mp gj).symm.trans ((hl i k).mp gk))
  · intro g
    rcases cases_good g with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨i,(hh i i).mpr rfl⟩
    exact ⟨_,(hl i _).mpr rfl⟩

lemma opening (ne : e ≠ r) (ht : 1 ≤ t) :
    EfxRelease.occupied (u e r t) e (start e r) ∧
    EfxRelease.cap (u e r t) e (start e r) e (start e r e) ∧
    (∀ i ∈ group e r, EfxTwin.V (u e r t i) (start e r i) = price n t + 10 * bonus n t) ∧
    (EfxTwin.V (u e r t r) (start e r r) = 4 * bonus n t - scale n) ∧
    (∀ i, i ≠ e → ∀ g ∈ start e r e, EfxTwin.V (u e r t i) {g} ≤ EfxTwin.V (u e r t i) (start e r i)) ∧
    EfxTwin.V (u e r t r) (start e r r) < EfxTwin.V (u e r t r) {high e, low e} := by
  have hs := scale_ge n
  have hb := bonus_ge n ht
  have hp := price_eq n t
  have vG (i) (hi : i ∈ group e r) :
      EfxTwin.V (u e r t i) (start e r i) = price n t + 10 * bonus n t := by
    obtain ⟨ie,ir⟩ := group_iff.mp hi
    simp [EfxTwin.V, additive_valuation, start, u, ie, ir]
  have vr : EfxTwin.V (u e r t r) (start e r r) = 4 * bonus n t - scale n := by
    simp [EfxTwin.V, additive_valuation, start, u, ne.symm]
  have ve : EfxTwin.V (u e r t e) (start e r e) = 11 * bonus n t := by
    simp [EfxTwin.V, additive_valuation, start, u, ne, ne.symm]
    <;> ring
  have single (i : Fin n) (g : Good n) :
      EfxTwin.V (u e r t i) {g} ≤ EfxTwin.V (u e r t i) (start e r i) := by
    by_cases ie : i = e
    · subst i
      rw [ve]
      simp only [EfxTwin.V, additive_valuation, sum_singleton, u, if_true]
      split_ifs <;> linarith
    by_cases ir : i = r
    · subst i
      rw [vr]
      simp only [EfxTwin.V, additive_valuation, sum_singleton, u, if_neg ne.symm, if_true]
      split_ifs <;> linarith
    rw [vG i (group_iff.mpr ⟨ie,ir⟩)]
    simp only [EfxTwin.V, additive_valuation, sum_singleton, u, if_neg ie, if_neg ir]
    split_ifs <;> linarith
  have cover (i j : Fin n) (je : j ≠ e) :
      Pass (u e r t i) (start e r i) (start e r j) := by
    intro x hx
    have two : (start e r j).card ≤ 2 := by
      by_cases jr : j = r <;> simp [start, je, jr, ne.symm]
    have one : ((start e r j).erase x).card ≤ 1 := by
      rw [card_erase_of_mem hx]
      omega
    by_cases h : ((start e r j).erase x).card = 0
    · rw [card_eq_zero.mp h]
      exact ((sm (positive e r ht i)).monotone (empty_subset _))
    obtain ⟨g,hg⟩ := card_eq_one.mp
      (show ((start e r j).erase x).card = 1 by omega)
    rw [hg]
    exact single i g
  refine ⟨⟨opening_allGoods ne, ?_, fun i _ => cover i⟩, cover e, vG, vr,
    fun i _ g _ => single i g, ?_⟩
  · intro i ie
    refine ⟨high i,?_⟩
    by_cases ir : i = r <;> simp [start, ie, ir, ne.symm]
  · rw [vr]
    simp [EfxTwin.V, additive_valuation, u, ne, ne.symm]
    <;> linarith
end EfxEntry

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier EfxEntry
namespace EfxEntry
variable {n t : ℕ} {e r i j : Fin n} {Y : Fin n → Seat n}
lemma entry_max_item (ne : e ≠ r) (ht : 1 ≤ t)
    {g : Good n} (gj : g ∈ start e r j) : u e r t i g ≤ u e r t j g := by
  have hs := scale_ge n
  have hb := bonus_ge n ht
  have hp := price_eq n t
  by_cases ij : i = j
  · subst i; exact le_rfl
  by_cases je : j = e
  · subst j
    simp only [start,if_true,if_false,if_pos rfl,mem_insert,mem_singleton] at gj
    by_cases ir : i = r
    · subst i
      rcases gj with rfl|rfl|rfl <;> simp [u,ne,ne.symm] <;> linarith
    rcases gj with rfl|rfl|rfl <;> simp [u,ne,ne.symm,ij,(Ne.symm ij),ir,(Ne.symm ir)] <;> linarith
  by_cases jr : j = r
  · subst j
    simp only [start,if_neg ne.symm,if_true,if_false,if_pos rfl,mem_singleton] at gj
    subst g
    by_cases ie : i = e
    · subst i; simp [u,ne,ne.symm] <;> linarith
    simp [u,ne,ne.symm,ie,ij] <;> linarith
  by_cases ie : i = e
  · subst i
    simp only [start,if_neg je,if_neg jr,mem_insert,mem_singleton] at gj
    rcases gj with rfl|rfl <;> simp [u,je,(Ne.symm je),jr] <;> linarith
  apply legacy_item ne ht ie
  simpa [before,start,je,jr] using gj

lemma entry_max (ne : e ≠ r) (ht : 1 ≤ t) (hd : is_partial_allocation Y) :
    (∑ i, EfxTwin.V (u e r t i) (Y i)) ≤ ∑ i, EfxTwin.V (u e r t i) (start e r i) := by
  have hc := opening_allGoods ne
  choose f hf using hc.2
  let w : Good n → ℝ := fun g => u e r t (f g) g
  have own (i : Fin n) (g : Good n) (hg : g ∈ start e r i) : w g = u e r t i g := by
    have eq : f g = i := by
      by_contra h
      exact disjoint_left.mp (hc.1 _ _ h) (hf g) hg
    simp [w,eq]
  have cover : univ.biUnion (start e r) = univ := by
    ext g
    exact iff_of_true (mem_biUnion.mpr ⟨f g,mem_univ _,hf g⟩) (mem_univ _)
  unfold EfxTwin.V additive_valuation
  calc
    _ ≤ ∑ i, ∑ g ∈ Y i, w g :=
      sum_le_sum fun _ _ => sum_le_sum fun g _ => entry_max_item ne ht (hf g)
    _ = ∑ g ∈ univ.biUnion Y, w g :=
      (sum_biUnion (f := w) (fun a _ b _ ab => hd a b ab)).symm
    _ ≤ ∑ g : Good n, w g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (positive e r ht (f g) g).le)
    _ = ∑ g ∈ univ.biUnion (start e r), w g := by rw [cover]
    _ = ∑ i, ∑ g ∈ start e r i, w g :=
      sum_biUnion (f := w) (fun a _ b _ ab => hc.1 a b ab)
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun g hg => own i g hg

lemma entry_test (ne : e ≠ r) (ht : 1 ≤ t) (i j : Fin n)
    (g : Good n) (hg : g ∈ start e r j) (ex : ¬(i = r ∧ j = e ∧ g = low r)) :
    EfxTwin.V (u e r t i) ((start e r j).erase g) ≤ EfxTwin.V (u e r t i) (start e r i) := by
  obtain ⟨oc,ce,vG,vr,_,_⟩ := opening ne ht
  by_cases je : j = e
  · subst j
    by_cases ie : i = e
    · subst i; exact (sm (positive e r ht e)).monotone (erase_subset _ _)
    have he : start e r e = {high e,low e,low r} := by simp [start]
    have hs := scale_ge n
    have hb := bonus_ge n ht
    have hp := price_eq n t
    by_cases ir : i = r
    · subst i
      rw [he] at hg ⊢
      rw [vr]
      simp only [mem_insert,mem_singleton] at hg
      rcases hg with rfl|rfl|rfl
      · simp [u,EfxTwin.V,additive_valuation,ne,ne.symm] <;> linarith
      · simp [u,EfxTwin.V,additive_valuation,ne,ne.symm] <;> linarith
      exact (ex ⟨rfl,rfl,rfl⟩).elim
    refine ((sm (positive e r ht i)).monotone (erase_subset _ _)).trans ?_
    rw [he,vG i (group_iff.mpr ⟨ie,ir⟩)]
    simp [u,EfxTwin.V,additive_valuation,ne,ne.symm,ie,(Ne.symm ie),ir,(Ne.symm ir)] <;> linarith
  by_cases ie : i = e
  · subst i;exact ce j je g hg
  exact oc.2.2 i ie j je g hg
end EfxEntry

open Finset EfxTwin EfxBarrier EfxEntry

theorem efx_one_deletion_instability {n t : ℕ} {e r : Fin n}
    (hn : 3 ≤ n) (ne : e ≠ r) (ht : 1 ≤ t) :
    ∃ (w : Fin n → Good n → ℝ) (X Z : Fin n → Seat n) (g : Good n) (a : ℝ),
      (∀ i x, 0 < w i x) ∧ 0 < a ∧ EfxRelease.allGoods X ∧
      (∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∑ i, EfxTwin.V (w i) (Y i)) ≤ ∑ i, EfxTwin.V (w i) (X i)) ∧
      g ∈ X e ∧ EfxTwin.V (w r) (X r) = (4 * (t:ℝ) - 1) * a ∧
      EfxTwin.V (w r) ((X e).erase g) = 4 * (t:ℝ) * a ∧
      (∀ i j x, x ∈ X j → ¬(i = r ∧ j = e ∧ x = g) →
        EfxTwin.V (w i) ((X j).erase x) ≤ EfxTwin.V (w i) (X i)) ∧
      EfxRelease.allGoods Z ∧ (∀ i j, i ≠ j → Pass (w i) (Z i) (Z j)) ∧
      (∀ i, i ≠ e → i ≠ r → EfxTwin.V (w i) (X i) = (20 * (t:ℝ)+1) * a ∧
        EfxTwin.V (w i) (Z i) = (10 * (t:ℝ)+1) * a) ∧
      ∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∀ i j, i ≠ j → Pass (w i) (Y i) (Y j)) →
          ∀ i, i ≠ e → i ≠ r → EfxTwin.V (w i) (Y i) ≤ (10 * (t:ℝ)+1) * a := by
  obtain ⟨pos,sz,bound⟩ := efx_entry_ceiling ne ht
  obtain ⟨az,fair,pay⟩ := recovery ne ht
  obtain ⟨oc,_,pg,vr,_,_⟩ := opening ne ht
  have _ := hn
  refine ⟨EfxEntry.u e r t,start e r,after e r,low r,scale n,pos,
    by linarith [scale_ge n],oc.1,fun _ hd => entry_max ne ht hd,by simp [start],
    ?_,?_,entry_test ne ht,az,fair,?_,?_⟩
  · rw [vr,bonus];ring
  · have eq : (start e r e).erase (low r) = {high e,low e} := by
      rw [show start e r e = {high e,low e,low r} by simp [start],
        erase_insert_of_ne (distinct e r),erase_insert_of_ne (low_inj.ne ne),erase_singleton,insert_empty_eq]
    rw [eq]
    simp [EfxTwin.V,additive_valuation,u,ne,ne.symm,bonus] <;> ring
  · intro i ie ir
    have mem : i ∈ group e r := group_iff.mpr ⟨ie,ir⟩
    exact ⟨by rw [pg i mem,price,bonus]; ring,pay i mem⟩
  intro Y dis ef i ie ir
  exact bound Y dis ef i (group_iff.mpr ⟨ie,ir⟩)
