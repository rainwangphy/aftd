import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSeated
import AFTD.Kb.GameTheoryEconomics.EfxVacancy
import AFTD.Kb.GameTheoryEconomics.EfxJointVacancy
import AFTD.Kb.GameTheoryEconomics.EfxNoHighVacancy
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOfPermuteAgents
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_vacancy_common_low

Topic: fair_division   Node: 87b892effd6b

Provenance: helper lemma. OP-7, first conditions stage for n ≥ 5. Combines N10 and the utility-improving rearrangement of the earlier four-agent campaign.

Suppose a nonnegative additive instance has no complete EFX allocation. For each distinguished agent i take any upper bound K(i) on the smaller i-value of a jointly vacant pair. In every assignment seating all agents other than r, some bundle can be left free by those same helpers and is worth at most K(i) to every i simultaneously.
-/

set_option maxHeartbeats 600000
open Finset

theorem efx_vacancy_common_low {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (hno : ¬ ∃ σ, is_efx_goods u σ)
    (K : Fin n → ℝ) (hk : ∀ i P Q, efx_joint_vacancy u i P Q →
      min (additive_valuation (u i) P) (additive_valuation (u i) Q) ≤ K i)
    (r : Fin n) (σ : Fin m → Fin n) (hs : ∀ i, i ≠ r → efx_seated u σ i) :
    ∃ j, efx_vacancy u r (bundle_of σ j) ∧
      ∀ i, additive_valuation (u i) (bundle_of σ j) ≤ K i := by
  classical
  let V := fun (i j : Fin n) => additive_valuation (u i) (bundle_of σ j)
  let good := fun p : Equiv.Perm (Fin n) =>
    ∀ i, i ≠ r → V i i ≤ V i (p i)
  let F := univ.filter good
  let I := univ.erase r
  have hF : F.Nonempty := ⟨Equiv.refl _,mem_filter.mpr
    ⟨mem_univ _,fun _ _ => le_rfl⟩⟩
  obtain ⟨p,hp,hmax⟩ := F.exists_max_image (fun q => ∑ i ∈ I, V i (q i)) hF
  have g := (mem_filter.mp hp).2
  have weak (i) (hi : i ≠ r) : V i (p r) ≤ V i (p i) := by
    by_contra! hh
    let q := (Equiv.swap i r).trans p
    have qi : q i = p r := by simp [q]
    have qj (j) (hj : j ≠ i) (hj' : j ≠ r) : q j = p j := by
      simp [q,Equiv.swap_apply_of_ne_of_ne hj hj']
    have hq : q ∈ F := by
      apply mem_filter.mpr
      refine ⟨mem_univ _,fun j hj => ?_⟩
      by_cases e : j = i
      · subst j; rw [qi]; exact (g i hi).trans hh.le
      rw [qj j e hj]
      exact g j hj
    apply (not_lt_of_ge (hmax q hq))
    apply sum_lt_sum
    · intro j hj
      by_cases e : j = i
      · subst j; rw [qi]; exact hh.le
      rw [qj j e (mem_erase.mp hj).1]
    exact ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,by rw [qi];exact hh⟩
  let τ := fun b => p.symm (σ b)
  have eq (i) : bundle_of τ i = bundle_of σ (p i) := bundle_of_permute_agents σ p i
  have seated (i) (hi : i ≠ r) : efx_seated u τ i := by
    intro j _ b hb
    rw [eq] at hb
    rw [eq,eq]
    refine le_trans ?_ (g i hi)
    unfold V
    by_cases h : i = p j
    · rw [← h] at hb ⊢
      rw [additive_valuation_erase_of_mem _ _ _ hb]
      exact sub_le_self _ (hu i b)
    exact hs i hi (p j) h b hb
  have vac : efx_vacancy u r (bundle_of σ (p r)) := ⟨τ,eq r,seated⟩
  refine ⟨p r,vac,fun i => ?_⟩
  by_cases hi : i = r
  · subst i
    exact efx_no_high_vacancy u r (hu r) hno (K r) (hk r) vac
  exact (le_min (weak i hi) le_rfl).trans
    (hk i (bundle_of σ (p i)) (bundle_of σ (p r))
      ⟨τ,r,Ne.symm hi,eq i,eq r,fun j _ hj => seated j hj⟩)
