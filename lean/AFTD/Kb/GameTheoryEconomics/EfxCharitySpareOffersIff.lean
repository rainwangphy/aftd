import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxRotateForDeletion
import AFTD.Kb.GameTheoryEconomics.EfxSpareOffers
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods

/-!
# efx_charity_spare_offers_iff

Topic: fair_division   Node: bc797a1a0f6b

Provenance: helper lemma. OP-7, IN-4019. Steps 70, 72 and 75. Compare arXiv:2612.45371 Section 4 on completion, arXiv:2612.11073 on universally small goods and arXiv:2102.10654 Section 4 on charity. Exact form of the reduction. A single nonempty spare with a safe recipient would be equivalent to the full target.

For any n≥4, m>n and nonnegative additive utilities, complete EFX exists if and only if there is a partial EFX assignment with a nonempty unassigned pool of at most n−3 goods satisfying charity and EfxOffer.Openings. Charity means every agent values her bundle at least as much as the pool.
-/

set_option maxHeartbeats 1400000
open Finset EfxTwin EfxOffer

theorem efx_charity_spare_offers_iff {n m : ℕ} (hn : 4 ≤ n) (hm : n < m)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g) :
    (∃ σ, is_efx_goods u σ) ↔
    ∃ (X : Fin n → Bag m) (U : Bag m), is_partial_allocation X ∧
      (∀ i j, i ≠ j → Pass (u i) (X i) (X j)) ∧
      (∀ i, Disjoint U (X i)) ∧ (∀ g, g ∈ U ∨ ∃ i, g ∈ X i) ∧
      (∀ i, EfxTwin.V (u i) U ≤ EfxTwin.V (u i) (X i)) ∧
      U.Nonempty ∧ U.card ≤ n - 3 ∧ Openings u X U := by
  classical
  constructor
  · rintro ⟨σ,h⟩
    let Y := bundle_of σ
    have dis : is_partial_allocation Y := fun i j ne => disjoint_left.mpr fun _ hi hj =>
      ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
    have large : ∃ j, ∃ g ∈ Y j, ∃ y ∈ Y j, y ≠ g := by
      have no : ¬ Function.Injective σ := fun z =>
        hm.not_ge (by simpa using Fintype.card_le_of_injective σ z)
      unfold Function.Injective at no
      push Not at no
      obtain ⟨a,b,eq,ne⟩ := no
      exact ⟨σ b,b,mem_filter.mpr ⟨mem_univ _,rfl⟩,a,mem_filter.mpr ⟨mem_univ _,eq⟩,ne⟩
    obtain ⟨p,s,g,gs,safe,top,pay,_⟩ :=
      efx_rotate_for_deletion (by omega) u hu Y dis h large
    let X i := (Y (p i)).erase g
    have restore : insert g (X s) = Y (p s) := insert_erase gs
    have other (i) (ne : i ≠ s) : X i = Y (p i) :=
      erase_eq_of_notMem (fun t => disjoint_left.mp (dis _ _ (p.injective.ne ne)) t gs)
    have low (i j) (ne : i ≠ j) : Pass (u i) (X i) (Y (p j)) := by
      by_cases e : i = s
      · subst i
        exact top (p j)
      rw [other i e]
      exact safe i j ne
    refine ⟨X,{g},fun i j ne => (dis _ _ (p.injective.ne ne)).mono
      (erase_subset _ _) (erase_subset _ _),?_,fun _ => disjoint_singleton_left.mpr
        (notMem_erase _ _),?_,?_,singleton_nonempty _,by rw [card_singleton]; omega,?_⟩
    · intro i j ne x hx
      apply le_trans _ (low i j ne x (mem_erase.mp hx).2)
      exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase x (erase_subset g (Y (p j))))
        (fun a _ _ => hu _ _)
    · intro x
      by_cases e : x = g
      · exact .inl (mem_singleton.mpr e)
      refine .inr ⟨p.symm (σ x),mem_erase.mpr ⟨e,?_⟩⟩
      rw [Equiv.apply_symm_apply]
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · intro i
      simpa only [EfxTwin.V,additive_valuation,sum_singleton] using pay i
    intro b bg T f _ prices
    have e := mem_singleton.mp bg
    subst b
    refine ⟨s,fun hs => ?_,fun i ne => .inl (by rw [restore]; exact low i s ne)⟩
    obtain ⟨neq,eq⟩ := mem_erase.mp (prices s hs).1
    exact neq (mem_singleton.mp eq)
  rintro ⟨X,U,dis,fair,fr,full,_,_,_,h⟩
  obtain ⟨σ,ef,_⟩ := efx_spare_offers u hu X U dis fair fr full h
  exact ⟨σ,ef⟩
