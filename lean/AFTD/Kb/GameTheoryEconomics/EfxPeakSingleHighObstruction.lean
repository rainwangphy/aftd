import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxEntrySingleHighLoss
import AFTD.Kb.GameTheoryEconomics.EfxReleasePricePeak
import AFTD.Kb.GameTheoryEconomics.EfxOneDeletionInstability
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
# efx_peak_single_high_obstruction

Topic: fair_division   Node: f7eecd3f3c5b

Provenance: helper lemma. OP-7, IN-4063. Experiment 103890, strengthening the obstruction of efx_one_deletion_instability by isolating one high occupied seat. Compare arXiv:2302.09633 §5 and efx_release_price_peak. See state/campaigns/efx_additive_exists_of_five_le/deficiency.md.

For natural n, distinct e and r in Fin n and an agent h belonging to the set EfxEntry.group e r of all agents other than e and r, there is a real additive profile w for n agents on EfxBarrier.Good n, a table X of bundles and a good g with all of the following properties. Every entry of w is positive. X is an EfxRelease.peak for the omission e. X maximizes the sum of own utilities among all disjoint partial allocations. Of agents j different from e, exactly h has a bundle whose value to e pays every occupied one-item deletion, meaning EfxRelease.cap w e X e (X j). Good g belongs to X e. Agent r values X r strictly less than X e with g removed. For all i,j and x in X j, unless i=r, j=e and x=g simultaneously, agent i values X j with x removed at most as highly as X i. Finally, in every disjoint partial assignment Y satisfying EfxTwin.Pass for every ordered pair of distinct agents, every i in EfxEntry.group e r strictly prefers X i to Y i. All values use EfxTwin.V. In these formulas a table is a function from Fin n to EfxBarrier.Seat n. At profile w write EfxTwin.V (w i) B for agent i's value of bundle B, passing the individual row (w i) as the first argument. EFX on a table Y means ∀ i j, i ≠ j → EfxTwin.Pass (w i) (Y i) (Y j), also using the single valuation (w i).
-/

set_option maxHeartbeats 1600000
open Finset EfxTwin EfxBarrier EfxEntry
open Finset EfxTwin EfxBarrier
namespace EfxEntry
variable {n t : ℕ} {e r h : Fin n}

lemma ventry_regular (hh : h ∈ group e r) (ht : 1 ≤ t) (i : Fin n)
    (B : EfxBarrier.Seat n) (single : ∀ g, v e r h t i g ≤ EfxTwin.V (v e r h t i) B) :
    EfxRelease.cap (v e r h t) e (start e r) i B := by
  intro j je x hx
  have two : (start e r j).card ≤ 2 := by
    rw [start,if_neg je]
    by_cases jr : j = r <;> simp [jr]
  have one : ((start e r j).erase x).card ≤ 1 := by
    rw [card_erase_of_mem hx]
    omega
  by_cases emp : ((start e r j).erase x).card = 0
  · rw [card_eq_zero.mp emp]
    exact (sm (vpositive hh ht i)).monotone (empty_subset _)
  obtain ⟨g,hg⟩ := card_eq_one.mp
    (show ((start e r j).erase x).card = 1 by omega)
  rw [hg]
  simpa [EfxTwin.V,additive_valuation] using single g

lemma ventry_cap_price (hh : h ∈ group e r) (ht : 1 ≤ t) (B : EfxBarrier.Seat n) :
    EfxRelease.cap (v e r h t) e (start e r) e B ↔
      10 * bonus n t ≤ EfxTwin.V (v e r h t e) B := by
  obtain ⟨he,hr⟩ := group_iff.mp hh
  constructor
  · intro c
    have a := c h he (low h) (by simp [start,he,hr])
    have eq : (start e r h).erase (low h) = {high h} := by
      rw [show start e r h = {high h,low h} by simp [start,he,hr],
        erase_insert_of_ne (distinct h h),erase_singleton,insert_empty_eq]
    rw [eq] at a
    have cost : EfxTwin.V (v e r h t e) {high h} = 10 * bonus n t := by
      simp [EfxTwin.V,additive_valuation,v,u,he,hr]
    rwa [cost] at a
  intro le
  apply ventry_regular hh ht
  intro g
  refine le_trans ?_ le
  simp [v,u]
  <;> split_ifs <;> linarith [scale_ge n,bonus_ge n ht]

lemma vcap_iff (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t)
    (j : Fin n) (je : j ≠ e) :
    EfxRelease.cap (v e r h t) e (start e r) e (start e r j) ↔ j = h := by
  rw [ventry_cap_price hh ht]
  obtain ⟨he,hr⟩ := group_iff.mp hh
  have hs := scale_ge n
  have hb := bonus_ge n ht
  by_cases jh : j = h
  · subst j
    simp [EfxTwin.V,additive_valuation,start,v,u,he,hr,he.symm] <;> linarith
  by_cases jr : j = r
  · subst j
    simp [EfxTwin.V,additive_valuation,start,v,u,ne,ne.symm,hr.symm] <;> linarith
  simp [EfxTwin.V,additive_valuation,start,v,u,je,(Ne.symm je),jr,jh] <;> linarith

lemma ventry_group (ht : 1 ≤ t) (i : Fin n) (hi : i ∈ group e r) :
    price n t < EfxTwin.V (v e r h t i) (start e r i) := by
  obtain ⟨ie,ir⟩ := group_iff.mp hi
  by_cases ih : i = h
  · subst h
    simp [EfxTwin.V,additive_valuation,start,v,u,ie,ir] <;>
      linarith [scale_ge n,bonus_ge n ht]
  simp [EfxTwin.V,additive_valuation,start,v,u,ie,ir,ih] <;>
    linarith [scale_ge n,bonus_ge n ht]

lemma ventry_test (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (i j : Fin n)
    (g : Good n) (hg : g ∈ start e r j) (ex : ¬(i = r ∧ j = e ∧ g = low r)) :
    EfxTwin.V (v e r h t i) ((start e r j).erase g) ≤ EfxTwin.V (v e r h t i) (start e r i) := by
  have hs := scale_ge n
  have hb := bonus_ge n ht
  have hp := price_eq n t
  by_cases ir : i = r
  · subst i
    have eq : v e r h t r = u e r t r := by funext x; simp [v,ne.symm]
    rw [eq]
    exact entry_test ne ht r j g hg ex
  by_cases ie : i = e
  · subst i
    by_cases je : j = e
    · subst j
      exact (sm (vpositive hh ht e)).monotone (erase_subset _ _)
    have ce : EfxRelease.cap (v e r h t) e (start e r) e (start e r e) := by
      rw [ventry_cap_price hh ht]
      simp [EfxTwin.V,additive_valuation,start,v,u,ne,ne.symm] <;> linarith
    exact ce j je g hg
  have pay := ventry_group (h:=h) ht i (group_iff.mpr ⟨ie,ir⟩)
  by_cases je : j = e
  · subst j
    have eh := (group_iff.mp hh).1.symm
    refine ((sm (vpositive hh ht i)).monotone (erase_subset _ _)).trans
      (le_trans ?_ pay.le)
    simp [EfxTwin.V,additive_valuation,start,v,u,ne,ne.symm,ie,(Ne.symm ie),ir,(Ne.symm ir),eh] <;> linarith
  have ci : EfxRelease.cap (v e r h t) e (start e r) i (start e r i) := by
    apply ventry_regular hh ht
    intro x
    refine le_trans ?_ pay.le
    simp [v,u,ie,ir]
    <;> split_ifs <;> linarith
  exact ci j je g hg

lemma vopening (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) :
    EfxRelease.occupied (v e r h t) e (start e r) ∧
    EfxRelease.cap (v e r h t) e (start e r) e (start e r e) ∧
    (∀ i ∈ group e r, price n t < EfxTwin.V (v e r h t i) (start e r i)) ∧
    EfxTwin.V (v e r h t r) (start e r r) < EfxTwin.V (v e r h t r) {high e, low e} := by
  obtain ⟨oc,_,_,_,_,want⟩ := opening ne ht
  have paid (i j) (je : j ≠ e) : Pass (v e r h t i) (start e r i) (start e r j) :=
    fun g hg => ventry_test ne hh ht i j g hg (fun ex => je ex.2.1)
  refine ⟨⟨oc.1,oc.2.1,fun i _ => paid i⟩,paid e,ventry_group ht,?_⟩
  have eq : v e r h t r = u e r t r := by funext x; simp [v,ne.symm]
  rwa [eq]
end EfxEntry

set_option maxHeartbeats 1800000
open Finset EfxTwin EfxBarrier EfxEntry
namespace EfxEntry
variable {n t : ℕ} {e r h i j : Fin n} {Y : Fin n → Seat n}
lemma vmax_item (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t)
    {g : Good n} (gj : g ∈ start e r j) : v e r h t i g ≤ v e r h t j g := by
  have hs := scale_ge n
  have hb := bonus_ge n ht
  have hp := price_eq n t
  obtain ⟨he,hr⟩ := group_iff.mp hh
  by_cases sp : g = high h
  · subst g
    have jh : j = h := by
      by_contra no
      exact disjoint_left.mp ((opening_allGoods ne).1 _ _ no) gj (by simp [start,he,hr])
    subst j
    by_cases ie : i = e
    · subst i
      simp [v,u,he,hr] <;> linarith
    by_cases ir : i = r
    · subst i
      simp [v,u,ne.symm,he,hr] <;> linarith
    simp [v,ie,ir,he,hr]
  have same : v e r h t j g = u e r t j g := by
    by_cases je : j = e
    · subst j
      simp only [start,if_true,if_false,if_pos rfl,mem_insert,mem_singleton] at gj
      rcases gj with rfl|rfl|rfl <;> simp [v]
    simp [v,je,sp]
  rw [same]
  exact (v_le_u hh ht i g).trans (entry_max_item ne ht gj)
lemma vmax (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) (hd : is_partial_allocation Y) :
    (∑ i, EfxTwin.V (v e r h t i) (Y i)) ≤ ∑ i, EfxTwin.V (v e r h t i) (start e r i) := by
  have hc := opening_allGoods ne
  choose f hf using hc.2
  let w : Good n → ℝ := fun g => v e r h t (f g) g
  have own (i : Fin n) (g : Good n) (hg : g ∈ start e r i) : w g = v e r h t i g := by
    have eq : f g = i := by
      by_contra no
      exact disjoint_left.mp (hc.1 _ _ no) (hf g) hg
    simp [w,eq]
  have cover : univ.biUnion (start e r) = univ := by
    ext g
    exact iff_of_true (mem_biUnion.mpr ⟨f g,mem_univ _,hf g⟩) (mem_univ _)
  unfold EfxTwin.V additive_valuation
  calc
    _ ≤ ∑ i, ∑ g ∈ Y i, w g :=
      sum_le_sum fun _ _ => sum_le_sum fun g _ => vmax_item ne hh ht (hf g)
    _ = ∑ g ∈ univ.biUnion Y, w g :=
      (sum_biUnion (f := w) (fun a _ b _ ab => hd a b ab)).symm
    _ ≤ ∑ g : Good n, w g :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => (vpositive hh ht (f g) g).le)
    _ = ∑ g ∈ univ.biUnion (start e r), w g := by rw [cover]
    _ = ∑ i, ∑ g ∈ start e r i, w g :=
      sum_biUnion (f := w) (fun a _ b _ ab => hc.1 a b ab)
    _ = _ := sum_congr rfl fun i _ => sum_congr rfl fun g hg => own i g hg

lemma vpeak (ne : e ≠ r) (hh : h ∈ group e r) (ht : 1 ≤ t) :
    EfxRelease.peak (v e r h t) e (start e r) := by
  obtain ⟨oc,ce,pay,_⟩ := vopening ne hh ht
  refine ⟨oc,ce,?_⟩
  intro Y oy cy inc
  obtain ⟨weak,j,je,lt⟩ := inc
  have big (k) (hk : k ∈ group e r) : price n t < EfxTwin.V (v e r h t k) (Y k) :=
    (pay k hk).trans_le (weak _ (group_iff.mp hk).1)
  have paid := vdemand ne hh ht oy.1.1 big (fun _ hk => cy _ (group_iff.mp hk).1)
  have sub : start e r e ⊆ Y e := by
    simpa only [start,if_true,insert_subset_iff,singleton_subset_iff] using paid
  apply (vmax ne hh ht oy.1.1).not_gt
  refine sum_lt_sum ?_ ⟨j,mem_univ _,lt⟩
  intro i _
  by_cases ie : i = e
  · subst i
    exact (sm (vpositive hh ht e)).monotone sub
  exact weak i ie
end EfxEntry

open Finset EfxTwin EfxBarrier EfxEntry

theorem efx_peak_single_high_obstruction {n : ℕ} {e r h : Fin n}
    (ne : e ≠ r) (hh : h ∈ group e r) :
    ∃ (w : Fin n → Good n → ℝ) (X : Fin n → Seat n) (g : Good n),
      (∀ i x, 0 < w i x) ∧ EfxRelease.peak w e X ∧
      (∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∑ i, EfxTwin.V (w i) (Y i)) ≤ ∑ i, EfxTwin.V (w i) (X i)) ∧
      (∀ j, j ≠ e → (EfxRelease.cap w e X e (X j) ↔ j = h)) ∧
      g ∈ X e ∧ EfxTwin.V (w r) (X r) < EfxTwin.V (w r) ((X e).erase g) ∧
      (∀ i j x, x ∈ X j → ¬(i = r ∧ j = e ∧ x = g) →
        EfxTwin.V (w i) ((X j).erase x) ≤ EfxTwin.V (w i) (X i)) ∧
      ∀ Y : Fin n → Seat n, is_partial_allocation Y →
        (∀ i j, i ≠ j → Pass (w i) (Y i) (Y j)) →
        ∀ i ∈ group e r, EfxTwin.V (w i) (Y i) < EfxTwin.V (w i) (X i) := by
  obtain ⟨_,_,big,hit⟩ := vopening ne hh (le_refl 1)
  refine ⟨v e r h 1,start e r,low r,vpositive hh le_rfl,vpeak ne hh le_rfl,
    fun _ dis => vmax ne hh le_rfl dis,vcap_iff ne hh le_rfl,by simp [start],
    ?_,ventry_test ne hh le_rfl,?_⟩
  · have eq : (start e r e).erase (low r) = {high e,low e} := by
      rw [show start e r e = {high e,low e,low r} by simp [start],
        erase_insert_of_ne (distinct e r),erase_insert_of_ne (low_inj.ne ne),erase_singleton,insert_empty_eq]
    rw [eq]
    exact hit
  intro Y dis ef i hi
  exact (efx_entry_single_high_loss ne hh le_rfl dis ef hi).trans_lt (big i hi)
